import MixedCutLastSource
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452SweepOlderPrefixLength (d : Nat) (A : List Nat) :
    (sweepOlderPrefix d A).length=A.length := by
  induction A generalizing d with
  | nil => rfl
  | cons h A ih => simp only [sweepOlderPrefix,List.length_cons,ih]

theorem h452SweepOlderPrefixAt (d : Nat) (A : List Nat) (i : Nat) (I : i<A.length) :
    (sweepOlderPrefix d A)[i]'(by rwa [h452SweepOlderPrefixLength])=A[i]-d*4^i := by
  induction A generalizing d i with
  | nil => simp at I
  | cons a A ih =>
    cases i with
    | zero => simp [sweepOlderPrefix]
    | succ i =>
      have T := ih (4*d) i (by simp only [List.length_cons] at I; omega)
      simp only [sweepOlderPrefix,List.getElem_cons_succ,Nat.pow_succ]
      rw [show d*(4^i*4)=(4*d)*4^i by ac_rfl]
      exact T

theorem h452NormalizeAgeAt (j : Nat) (A : List Nat) (i : Nat) (I : i<A.length) :
    (h452Normalize33Age j A)[i]'(by rwa [h452NormalizeAgeLength])=
      A[i]-h452Normalize33Reserve (j+i) := by
  induction A generalizing i j with
  | nil => simp at I
  | cons a A ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have T := ih (j+1) i (by simp only [List.length_cons] at I; omega)
      simp only [h452Normalize33Age,List.getElem_cons_succ]
      rw [show j+(i+1)=j+1+i by omega]
      exact T

theorem h452CutFifthLastArithmetic (b h : Nat) (S : List Nat) (L : 5≤S.length)
    (Q : S[4]'(by omega)=2*(h-2)+1) :
    let A := (2*b+7)::sweepOlderPrefix 44 (h452Normalize33Age 0 S.reverse)
    A[A.length-5]'(by
      simp only [A]
      simp only [List.length_cons,h452SweepOlderPrefixLength,h452NormalizeAgeLength,List.length_reverse]
      omega)=2*(h-2)+1-(48*4^(S.length-5)-4) := by
  let i := S.length-5
  have I : i<S.reverse.length := by simp only [i,List.length_reverse]; omega
  have E : S.length+1-5=i+1 := by dsimp [i]; omega
  dsimp only
  simp only [List.length_cons,h452SweepOlderPrefixLength,h452NormalizeAgeLength,List.length_reverse]
  simp only [E,List.getElem_cons_succ]
  rw [h452SweepOlderPrefixAt 44 _ i (by rw [h452NormalizeAgeLength]; exact I)]
  rw [h452NormalizeAgeAt 0 _ i I,Nat.zero_add,List.getElem_reverse]
  have F : S.length-1-i=4 := by dsimp [i]; omega
  simp only [F,Q]
  have C := h452Normalize33ReserveClosed i
  have N : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  change 2*(h-2)+1-h452Normalize33Reserve i-44*4^i=2*(h-2)+1-(48*4^i-4)
  omega

theorem h452CalibratedCutFifthLastFormula (m U : Nat)
    (X : 2*U+2=64*4^m+76250534*4^348-24) (A : 2≤U) :
    2*(U-2)+1-(48*4^m-4)=16*4^m+76250534*4^348-25 := by
  have N : 1≤(4:Nat)^m := Nat.one_le_pow _ _ (by decide)
  omega

#print axioms h452CutFifthLastArithmetic
#print axioms h452CalibratedCutFifthLastFormula
end BB6.H452
