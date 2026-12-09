import H452TallCutTail

namespace BB6.H452

def TallCutEntry.nextDigitOne (p : TallCutEntry) : Option TallCutEntry :=
  if decide (5≤p.head ∧ p.head%2=1) && checkClockBudgetAged 4 p.rails then
    match clockSweep 4 p.rails with
    | c::R => some ⟨p.time+14+coreCount (p.rails.length-1),
        p.head-3,c,R,(.Z,0)::(.W,p.a+2)::p.suffix⟩
    | [] => none
  else none

/-- All four zero-based child digits, checked against the real budget. -/
def TallCutEntry.nextAnyDigit (p : TallCutEntry) (d : Nat) : Option TallCutEntry :=
  if d=1 then p.nextDigitOne else p.nextCutDigit d

private theorem nextDigitOne_sound (p q : TallCutEntry)
    (cert : p.nextDigitOne=some q) (H : MacroAt p.time p.config) :
    MacroAt q.time q.config := by
  rcases p with ⟨n,a,w,R,T⟩
  have C : (decide (5≤w ∧ w%2=1) && checkClockBudgetAged 4 R)=true := by
    cases C0 : (decide (5≤w ∧ w%2=1) && checkClockBudgetAged 4 R)
    · unfold TallCutEntry.nextDigitOne at cert
      change (if decide (5≤w ∧ w%2=1) && checkClockBudgetAged 4 R then _ else _) = some q at cert
      rw [C0] at cert
      simp at cert
    · rfl
  simp only [Bool.and_eq_true,decide_eq_true_eq] at C
  have E : ∃ b, w=2*b+5 := ⟨(w-5)/2,by omega⟩
  rcases E with ⟨b,rfl⟩
  cases R with
  | nil => simp [checkClockBudgetAged] at C
  | cons c R =>
    have H0 : MacroAt n
      ⟨.mBR,(.O,2)::(.W,a+2)::T,
       (.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::corePack (c::R)⟩ := H
    obtain ⟨e,S,Ed,H1⟩ := h452TallEnterSecond a b c R T
      (checkClockBudgetAgedSound 4 _ C.2) H0
    simp [TallCutEntry.nextDigitOne,C.1,C.2,Ed] at cert
    subst q
    have B : 2*b+5-3+2=2*b+4 := by omega
    simpa [TallCutEntry.config,B] using H1

theorem TallCutEntry.nextAnyDigit_sound (p q : TallCutEntry) (d : Nat)
    (cert : p.nextAnyDigit d=some q) (H : MacroAt p.time p.config) :
    MacroAt q.time q.config := by
  by_cases D : d=1
  · subst d
    exact nextDigitOne_sound p q cert H
  · simp [TallCutEntry.nextAnyDigit,D] at cert
    exact p.nextCutDigit_sound q d cert H

def h452TallRunMixed : List Nat → TallCutEntry → Option TallCutEntry
  | [],p => some p
  | d::ds,p => (p.nextAnyDigit d).bind (h452TallRunMixed ds)

theorem h452TallRunMixed_sound (ds : List Nat) (p q : TallCutEntry)
    (cert : h452TallRunMixed ds p=some q) (H : MacroAt p.time p.config) :
    MacroAt q.time q.config := by
  induction ds generalizing p with
  | nil => exact (Option.some.inj cert) ▸ H
  | cons d ds ih =>
    cases E : p.nextAnyDigit d with
    | none => simp [h452TallRunMixed,E] at cert
    | some r =>
      simp [h452TallRunMixed,E] at cert
      exact ih r cert (p.nextAnyDigit_sound r d E H)

private theorem mixedSweepZero (rs : List Nat) : clockSweep 0 rs=rs := by
  induction rs with
  | nil => rfl
  | cons h T ih =>
    cases T with
    | nil => rfl
    | cons c R => simpa [clockSweep] using congrArg (List.cons h) ih

/-- Exact right output, independent of which checked child digit was used. -/
theorem h452TallMixedDigitRight (p q : TallCutEntry) (d : Nat)
    (H : p.nextAnyDigit d=some q) :
    q.head::q.rails=clockSweep (4*d) p.rails := by
  rcases d with _ | _ | _ | _ | d
  · simp only [TallCutEntry.nextAnyDigit,show (0:Nat)≠1 by decide,ite_false,TallCutEntry.nextCutDigit] at H
    split at H
    · cases E : p.rails with
      | nil => simp [E] at H
      | cons c R =>
        rw [E] at H
        cases H
        simp [mixedSweepZero]
    · cases H
  · simp only [TallCutEntry.nextAnyDigit,ite_true,TallCutEntry.nextDigitOne] at H
    split at H
    · cases E : clockSweep 4 p.rails with
      | nil => simp [E] at H
      | cons c R => rw [E] at H; cases H; rfl
    · cases H
  · simp only [TallCutEntry.nextAnyDigit,show (2:Nat)≠1 by decide,ite_false,TallCutEntry.nextCutDigit] at H
    split at H
    · cases E : clockSweep 8 p.rails with
      | nil => simp [E] at H
      | cons c R => rw [E] at H; cases H; rfl
    · cases H
  · simp only [TallCutEntry.nextAnyDigit,show (3:Nat)≠1 by decide,ite_false,TallCutEntry.nextCutDigit,TallCutEntry.nextFourth] at H
    split at H
    · cases E : clockSweep 12 p.rails with
      | nil => simp [E] at H
      | cons c R => rw [E] at H; cases H; rfl
    · cases H
  · simp [TallCutEntry.nextAnyDigit,TallCutEntry.nextCutDigit] at H

private theorem mixedSweepDrop (n a : Nat) (rs : List Nat) :
    (clockSweep a rs).drop n = clockSweep (4^n*a) (rs.drop n) := by
  induction n generalizing a rs with
  | zero => simp
  | succ n ih =>
    cases rs with
    | nil => rfl
    | cons w ts =>
      cases ts with
      | nil => simp [clockSweep]
      | cons c R =>
        simpa [clockSweep,Nat.pow_succ,Nat.mul_assoc] using ih (4*a) (c::R)

def h452TallChildAddress : List Nat → Nat
  | [] => 0
  | d::ds => 4^ds.length*d+h452TallChildAddress ds

/-- The right sweep of a successful mixed-child path is simply four
times its padded base-four address, starting at its surviving suffix. -/
theorem h452TallMixedRight (ds : List Nat) (p q : TallCutEntry)
    (H : h452TallRunMixed ds p=some q) :
    q.head::q.rails=clockSweep (4*h452TallChildAddress ds) ((p.head::p.rails).drop ds.length) := by
  induction ds generalizing p with
  | nil =>
    have E := Option.some.inj H
    subst q
    simp [h452TallChildAddress,mixedSweepZero]
  | cons d ds ih =>
    cases E : p.nextAnyDigit d with
    | none => simp [h452TallRunMixed,E] at H
    | some r =>
      simp [h452TallRunMixed,E] at H
      rw [ih r H,h452TallMixedDigitRight p r d E,mixedSweepDrop,clockSweep_add]
      simp only [h452TallChildAddress,List.length_cons,List.drop_succ_cons,Nat.mul_add]
      rw [show 4^ds.length*(4*d)=4*(4^ds.length*d) by ac_rfl]

def h452TallDigitOffset : Nat → Nat
  | 0 => 7
  | 1 => 14
  | 2 => 39
  | 3 => 46
  | _ => 0

def h452TallDigitOffsets : List Nat → Nat
  | [] => 0
  | d::ds => h452TallDigitOffset d+h452TallDigitOffsets ds

private theorem mixedDigitLength (p q : TallCutEntry) (d : Nat)
    (H : p.nextAnyDigit d=some q) : q.rails.length+1=p.rails.length := by
  have E := congrArg List.length (h452TallMixedDigitRight p q d H)
  rw [clockSweep_length] at E
  exact E

private theorem mixedDigitClock (p q : TallCutEntry) (d : Nat)
    (H : p.nextAnyDigit d=some q) :
    q.time=p.time+h452TallDigitOffset d+d*coreCount (p.rails.length-1) := by
  rcases d with _ | _ | _ | _ | d
  · simp only [TallCutEntry.nextAnyDigit,show (0:Nat)≠1 by decide,ite_false,TallCutEntry.nextCutDigit] at H
    split at H
    · cases E : p.rails with
      | nil => simp [E] at H
      | cons c R => rw [E] at H; cases H; simp [h452TallDigitOffset]
    · cases H
  · simp only [TallCutEntry.nextAnyDigit,ite_true,TallCutEntry.nextDigitOne] at H
    split at H
    · cases E : clockSweep 4 p.rails with
      | nil => simp [E] at H
      | cons c R => rw [E] at H; cases H; simp [h452TallDigitOffset]
    · cases H
  · simp only [TallCutEntry.nextAnyDigit,show (2:Nat)≠1 by decide,ite_false,TallCutEntry.nextCutDigit] at H
    split at H
    · cases E : clockSweep 8 p.rails with
      | nil => simp [E] at H
      | cons c R => rw [E] at H; cases H; rfl
    · cases H
  · simp only [TallCutEntry.nextAnyDigit,show (3:Nat)≠1 by decide,ite_false,TallCutEntry.nextCutDigit,TallCutEntry.nextFourth] at H
    split at H
    · cases E : clockSweep 12 p.rails with
      | nil => simp [E] at H
      | cons c R => rw [E] at H; cases H; rfl
    · cases H
  · simp [TallCutEntry.nextAnyDigit,TallCutEntry.nextCutDigit] at H

/-- Exact mixed clock in Nat, keeping the negative per-digit corrections
on the left as nineteen times the digit sum. -/
theorem h452TallMixedClock (ds : List Nat) (p q : TallCutEntry)
    (H : h452TallRunMixed ds p=some q) :
    q.rails.length+ds.length=p.rails.length ∧
    q.time+19*ds.sum=p.time+
      72*h452TallChildAddress ds*4^(p.rails.length-ds.length)+h452TallDigitOffsets ds := by
  induction ds generalizing p with
  | nil =>
    have E := Option.some.inj H
    subst q
    simp [h452TallChildAddress,h452TallDigitOffsets]
  | cons d ds ih =>
    cases E : p.nextAnyDigit d with
    | none => simp [h452TallRunMixed,E] at H
    | some r =>
      simp [h452TallRunMixed,E] at H
      obtain ⟨L,Time⟩ := ih r H
      have R := mixedDigitLength p r d E
      have Step := mixedDigitClock p r d E
      have M : r.rails.length-ds.length = p.rails.length-(ds.length+1) := by omega
      have P : p.rails.length-1=ds.length+(p.rails.length-(ds.length+1)) := by omega
      have C : d*coreCount (p.rails.length-1)+19*d=72*d*4^(p.rails.length-1) := by
        calc
          _ = d*(coreCount (p.rails.length-1)+19) := by rw [Nat.mul_add,Nat.mul_comm 19 d]
          _ = _ := by rw [coreCount_formula]; ac_rfl
      have Powers : 72*d*4^(p.rails.length-1)=
          72*(4^ds.length*d)*4^(p.rails.length-(ds.length+1)) := by
        rw [P,Nat.pow_add]
        ac_rfl
      rw [Powers] at C
      refine ⟨by simp; omega,?_⟩
      simp only [List.sum_cons,List.length_cons,h452TallChildAddress,h452TallDigitOffsets,
        Nat.mul_add,Nat.add_mul]
      rw [M,Step] at Time
      omega

#print axioms h452TallMixedClock
#print axioms TallCutEntry.nextAnyDigit_sound
#print axioms h452TallRunMixed_sound
#print axioms h452TallMixedDigitRight
#print axioms h452TallMixedRight
end BB6.H452
