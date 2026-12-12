import F368SymbolicPath

/- Every successful literal fused episode has a path in the
symbolic word transducer, with both endpoint tapes encoded.
The theorem includes the alternate D1 endpoint, not just
a logical implication on already classified successful traces. -/
namespace BB6.F368.PhysicalPath
open BB6.F368.TwoSweep
open BB6.F368.ReverseSweep
open BB6.F368.BufferedStep
open BB6.F368.BufferedWire
open BB6.F368.SymbolicOuter
open BB6.F368.SymbolicPath
open BB6.F368.RightLanguage (Lang)

def sees (u v : List Nat) : Prop :=
  ∃ s w fin, Path .far u w s ∧ finish s=some fin ∧ v=[0,0]++w++fin

def rightInput (vs : List Bool) (v : Bool) (ts : List Bool) : List Bool :=
  rightWords (vs++[v])++false::ts

theorem rightInputSide (vs : List Bool) (v : Bool) (ts : List Bool) :
    pre (rightInput vs v ts) zeroSide=
      pre (rightWords (vs++[v])) (push false (pre ts zeroSide)) := by
  rw [rightInput,preAppend]; rfl

theorem splitSnoc {as bs : List Bool} {a b : Bool} (H : as++[a]=bs++[b]) :
    as=bs ∧ a=b := by
  have E := congrArg List.reverse H
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons.injEq] at E
  exact ⟨List.reverse_inj.mp E.2,E.1⟩

theorem encodedRightInput (v x : Bool) (vs ts ell : List Bool) :
    encode x ell (rightInput vs v ts)=
      bits ts.reverse++[0,bit v,1]++bits (grouped vs.reverse)++[2,bit x]++bits ell := by
  unfold encode rightInput
  rw [reversedRightInput]
  simp [bits,bit,grouped,reversePairs,List.append_assoc]

theorem normalizedDatum (v : Bool) (vs ts : List Bool)
    (pr : Prefix101 (pre (rightInput vs v ts) zeroSide)) :
    vs≠[] ∧ lastSeen v vs.reverse=false := by
  obtain ⟨S,hs⟩ := pr
  rw [rightInputSide] at hs
  cases vs with
  | nil =>
    have H := congrFun hs 2
    contradiction
  | cons b vs =>
    refine ⟨by simp,?_⟩
    have B : b=false := congrFun hs 1
    rw [List.reverse_cons,lastSeenAppend,B]
    rfl

def rightOutput (wr ts : List Bool) : List Bool :=
  (wr.reverse++false::ts)++[false,false]

private theorem twoZeros : pre [false,false] zeroSide=zeroSide := by
  funext n
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem outputSide (wr ts : List Bool) :
    pre (rightOutput wr ts) zeroSide = pre wr.reverse (push false (pre ts zeroSide)) := by
  rw [rightOutput,preAppend,twoZeros,preAppend]; rfl

theorem outputWord (h : Bool) (left wr ts : List Bool) :
    encode h left (rightOutput wr ts)=
      [0,0]++(bits ts.reverse++[0]++(bits wr++[2,bit h]++bits left)) := by
  unfold encode rightOutput
  simp [bits,bit,List.reverse_append,List.append_assoc]

/-- Every normalized finite A input with its right delimiter
explicit either reaches D1, or its actual A endpoint is represented
by a successful padded transducer word. -/
theorem physicalWordPaths (x v : Bool) (ell vs ts : List Bool)
    (pr : Prefix101 (pre (rightInput vs v ts) zeroSide))
    (hr : Lang (pre (rightInput vs v ts) zeroSide)) :
    (∃ n J K, 0<n ∧ zrun n (a x (pre ell zeroSide) (pre (rightInput vs v ts) zeroSide))=
      some (d1 J K)) ∨
    (∃ (n : Nat) (h : Bool) (lo ro : List Bool), 0<n ∧
      zrun n (a x (pre ell zeroSide) (pre (rightInput vs v ts) zeroSide))=
        some (a h (pre lo zeroSide) (pre ro zeroSide)) ∧
      sees (encode x ell (rightInput vs v ts)) (encode h lo ro)) := by
  obtain ⟨vb,ds,T,cs,c,A,B,_,Z,E,M,_⟩ := wireLiteral x ell (rightInput vs v ts) pr hr
  rw [rightInputSide] at A
  obtain ⟨eq,S⟩ := alignment A
  obtain ⟨dv,vv⟩ := splitSnoc eq
  subst ds
  subst vb
  subst T
  have nz : 0<2*(vs.length+1)+(if v then 2 else 4)+3+c.clock := by omega
  cases c with
  | openRun k t p w =>
    have N : (run State.start (ReverseSweep.bank x vs++ell++List.replicate 12 false)).1=.active t p :=
      congrArg Prod.fst M
    rw [N] at E
    rcases E with H|H <;> contradiction
  | stopRun k l wr => exact Or.inl ⟨_,_,_,nz,Z⟩
  | doneRun k h lo wr =>
    have W : run .start (ReverseSweep.bank x vs++ell++List.replicate 12 false)=
        (.copy,bits wr++[2,bit h]++bits lo) := M
    have e : ReverseSweep.bank x vs = virtuals vs.reverse++virtual x := rfl
    rw [e] at W
    obtain ⟨nonempty,last⟩ := normalizedDatum _ _ _ pr
    have ds : vs.reverse≠[] := by simpa using nonempty
    obtain ⟨s,w,fin,D,F,V⟩ := wholePath v x vs.reverse ts ell ds last (congrArg Prod.fst W)
    refine Or.inr ⟨_,h,lo,rightOutput wr ts,nz,?_,s,w,fin,?_,F,?_⟩
    · rw [outputSide]
      exact Z
    · rw [encodedRightInput]
      exact D
    · change encode h lo (rightOutput wr ts)=[0,0]++(w++fin)
      rw [outputWord,V,W]

#print axioms physicalWordPaths
end BB6.F368.PhysicalPath
