import H452NextUpperGapEdges
import H452NextElevenVector
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452GapBudgetOfIndices (k : Nat) (R : List Nat) (N : R≠[])
    (Parity : ∀ (i : Nat) (I : i<R.length), R[i]%2=1)
    (Pay : ∀ (i : Nat) (I : i<R.length), i+1<R.length → k*4^i+1≤R[i]) :
    ClockBudget k R := by
  induction R generalizing k with
  | nil => exact False.elim (N rfl)
  | cons a R ih =>
    cases R with
    | nil => exact Parity 0 (by simp)
    | cons b R =>
      refine ⟨Parity 0 (by simp),?_,ih (4*k) (by simp) ?_ ?_⟩
      · have P := Pay 0 (by simp) (by simp)
        change k*4^0+1≤a at P
        simpa only [Nat.pow_zero,Nat.mul_one] using P
      · intro i I
        exact Parity (i+1) (by simp only [List.length_cons] at I ⊢; omega)
      · intro i I J
        have D := Pay (i+1) (by simp only [List.length_cons] at I ⊢; omega)
          (by simp only [List.length_cons] at J ⊢; omega)
        rw [Nat.pow_succ,show k*(4^i*4)=(4*k)*4^i by ac_rfl] at D
        exact D

theorem h452GapPaidPacket (P : List Nat) (K M F : Nat)
    (Len : P.length=345)
    (Odd : ∀ (i : Nat) (I : i<P.length), P[i]%2=1)
    (Pay : ∀ (i : Nat) (I : i<P.length), 3074958752*4^i+1≤P[i])
    (KO : K%2=0) (MO : M%2=0) (FO : F%2=1)
    (KK : 3074958752*4^345+1≤K-5)
    (MM : 3074958752*4^346+1≤M-41) :
    ClockBudget 3074958752 (P++[K-5,M-41,F]) := by
  let R := P++[K-5,M-41,F]
  have L : R.length=348 := by simp [R,Len]
  apply h452GapBudgetOfIndices _ _ (by intro Z; change R=[] at Z; simp [Z] at L)
  · intro i I
    change i<R.length at I
    by_cases J : i<P.length
    · simpa only [R,List.getElem_append_left J] using Odd i J
    · have C : i=345 ∨ i=346 ∨ i=347 := by omega
      simp only [R,List.getElem_append_right (by omega : P.length≤i)]
      rcases C with rfl | rfl | rfl
      · simp only [Len,Nat.sub_self,List.getElem_cons_zero]
        omega
      · simp only [Len,show (346:Nat)-345=1 by decide,List.getElem_cons_succ,List.getElem_cons_zero]
        omega
      · simp only [Len,show (347:Nat)-345=1+1 by decide,List.getElem_cons_succ,List.getElem_cons_zero]
        exact FO
  · intro i I J
    change i<R.length at I
    change i+1<R.length at J
    by_cases A : i<P.length
    · simpa only [R,List.getElem_append_left A] using Pay i A
    · have C : i=345 ∨ i=346 := by omega
      simp only [R,List.getElem_append_right (by omega : P.length≤i)]
      rcases C with rfl | rfl
      · simpa only [Len,Nat.sub_self,List.getElem_cons_zero] using KK
      · simpa only [Len,show (346:Nat)-345=1 by decide,List.getElem_cons_succ,List.getElem_cons_zero] using MM

#print axioms h452GapPaidPacket
end BB6.H452
