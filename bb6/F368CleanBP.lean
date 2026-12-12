import F368BufferedFrame
import F368ReverseSweep
import F368LeftProvenance

/- The actual buffered scanner cannot make a seam-capable B/P
return from a clean old left. The claim is not a full clean
invariant: a clean source may still produce an interior pair. -/
namespace BB6.F368.CleanBP
open BB6.F368.TwoSweep
open BB6.F368.ThinGate
open BB6.F368.BufferedStep
open BB6.F368.LeftProvenance (Has11)

def Safe (s : Scan) : List Bool → Prop
  | [] => True
  | b::bs =>
    (¬(s=.one .p ∧ b=true ∧ bs.headD false=true)) ∧ Safe (readBit s b) bs

def pairBits (ds : List Bool) : List Bool := ds.flatMap fun b => [false,b]

private theorem pairNoOne (s : Scan) (H : PairSafe s) : readBit s false≠.one .p := by
  cases s <;> (try (rename_i m; cases m)) <;> simp_all [PairSafe,readBit]

theorem safePairPre (ds tail : List Bool) (s : Scan) (P : PairSafe s)
    (H : Safe (ds.foldl pairStep s) tail) : Safe s (pairBits ds++tail) := by
  induction ds generalizing s with
  | nil => exact H
  | cons b ds ih =>
    change Safe s (false::b::(pairBits ds++tail))
    refine ⟨(by intro F; exact Bool.noConfusion F.2.1),⟨?_,?_⟩⟩
    · intro F
      exact pairNoOne s P F.1
    · exact ih (pairStep s b) (pairSafeTwo P b) H

private theorem leftHead (w : List Bool) :
    pre w zeroSide 0=w.headD false := by cases w <;> rfl

theorem cleanSuffixSafe (s : Scan) (w : List Bool) (H : ¬ Has11 (pre w zeroSide)) :
    Safe s w := by
  induction w generalizing s with
  | nil => trivial
  | cons b w ih =>
    refine ⟨?_,ih _ ?_⟩
    · intro F
      apply H
      refine ⟨0,F.2.1,?_⟩
      change pre w zeroSide 0=true
      rw [leftHead]
      exact F.2.2
    · intro X
      obtain ⟨i,B,C⟩ := X
      exact H ⟨i+1,B,C⟩

theorem safeAfterPrefix (s : Scan) (as bs : List Bool)
    (H : Safe s (as++bs)) : Safe (as.foldl readBit s) bs := by
  induction as generalizing s with
  | nil => exact H
  | cons b as ih =>
    have K : Safe (readBit s b) (as++bs) := H.2
    exact ih _ K

theorem bankAsPairs (x : Bool) (vs : List Bool) :
    ReverseSweep.bank x vs=pairBits ((vs.reverse.map not)++[!x]) := by
  have E (w : List Bool) : w.flatMap ReverseSweep.pair = pairBits (w.map not) := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      change [false,!b]++w.flatMap ReverseSweep.pair=[false,!b]++pairBits (w.map not)
      rw [ih]
  unfold ReverseSweep.bank pairBits
  rw [List.flatMap_append,E]
  rfl

theorem cleanBootSafe (x : Bool) (vs : List Bool) (cs ell : List Bool)
    (bank : ReverseSweep.bank x vs=[false,true,false]++cs)
    (clean : ¬Has11 (pre (ell++List.replicate 12 false) zeroSide)) :
    Safe (.start .p) (cs++ell++List.replicate 12 false) := by
  let digits := vs.reverse.map not++[!x]
  have H := safePairPre digits (ell++List.replicate 12 false) (.start .qp) trivial
    (cleanSuffixSafe _ _ clean)
  change Safe (.start .qp) (pairBits digits++(ell++List.replicate 12 false)) at H
  have V : pairBits digits=ReverseSweep.bank x vs := (bankAsPairs x vs).symm
  rw [V,bank,List.append_assoc] at H
  have K := safeAfterPrefix (.start .qp) [false,true,false] (cs++(ell++List.replicate 12 false)) H
  change Safe (.start .p) (cs++(ell++List.replicate 12 false)) at K
  simpa only [List.append_assoc] using K

def SeamFreeShape (c : Zip) : Prop :=
  c.bit=true ∨ c.l 0=false ∨ (∃ T, c.r=P (Q (P T))) ∨ (∃ T, c.r=P (Q (Q T)))

def DoneSafe (r : Trace) (R : Side) : Prop :=
  match r with
  | .doneRun _ h l w => SeamFreeShape (a h (pre l zeroSide) (pre w.reverse R))
  | _ => True

private theorem frontSafe (r : Trace) (k : Nat) (w : List Bool) (R : Side) :
    DoneSafe (r.front k w) R=DoneSafe r (pre w.reverse R) := by
  cases r <;> simp [Trace.front,DoneSafe,List.reverse_append,preAppend]

private theorem commandDone (t : Top) (p : Pending) (b : Bool) (bs : List Bool) (R : Side)
    (H : t.ready R) (S : ¬(control t p=.one .p ∧ b=true ∧ bs.headD false=true))
    {k : Nat} {h : Bool} {ell w : List Bool} (E : act t p b=.done k h ell w) :
    SeamFreeShape (a h (pre (ell++bs) zeroSide) (pre w.reverse R)) := by
  cases p <;> cases b <;> cases t <;> try contradiction
  · have F : ell=[] ∧ h=false ∧ w=[true,false,true,false,true] := by
      injection E with _ Hh Hl Hw
      exact ⟨Hl.symm,Hh.symm,Hw.symm⟩
    obtain ⟨rfl,rfl,rfl⟩ := F
    apply Or.inr
    apply Or.inl
    change pre bs zeroSide 0=false
    rw [leftHead]
    cases J : bs.headD false
    · rfl
    · exact False.elim (S ⟨rfl,rfl,J⟩)
  · injection E with _ h'
    exact Or.inl h'.symm
  · obtain ⟨T,rfl⟩ := H
    injection E with _ _ _ W
    subst w
    exact Or.inr (Or.inr (Or.inl ⟨T,rfl⟩))
  · obtain ⟨T,rfl⟩ := H
    injection E with _ _ _ W
    subst w
    exact Or.inr (Or.inr (Or.inr ⟨T,rfl⟩))
  · injection E with _ h'
    exact Or.inl h'.symm
  · injection E with _ h'
    exact Or.inl h'.symm

theorem streamSafe (t : Top) (p : Pending) (w : List Bool) (R : Side)
    (H : t.ready R) (K : Safe (control t p) w) :
    DoneSafe (stream t p w) R := by
  induction w generalizing t p R with
  | nil => trivial
  | cons b bs ih =>
    have D := actSound t p b (pre bs zeroSide) R H
    cases E : act t p b with
    | keep k u p' w =>
      rw [E] at D
      have state : control u p'=readBit (control t p) b := by
        simpa only [E,Command.control] using actControl t p b
      have safe : Safe (control u p') bs := state.symm ▸ K.2
      rw [stream,E,frontSafe]
      exact ih _ _ _ D.1 safe
    | done k h l w =>
      rw [stream,E]
      exact commandDone t p b bs R H K.1 E
    | stop k w => rw [stream,E]; trivial

#print axioms cleanBootSafe
#print axioms streamSafe
end BB6.F368.CleanBP
