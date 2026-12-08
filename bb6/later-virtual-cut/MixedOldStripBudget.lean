import MixedBorrowedStrip
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452ClockBudgetDropExact (q n : Nat) (A : List Nat)
    (N : A.drop n≠[]) (B : ClockBudget q A) : ClockBudget (q*4^n) (A.drop n) := by
  induction n generalizing q A with
  | zero => simpa using B
  | succ n ih =>
    cases A with
    | nil => exact (N rfl).elim
    | cons h A =>
      cases A with
      | nil => exact (N (by simp)).elim
      | cons h' A =>
        have N0 : (h'::A).drop n≠[] := N
        change ClockBudget (q*4^(n+1)) ((h'::A).drop n)
        rw [Nat.pow_succ,show q*(4^n*4)=(4*q)*4^n by ac_rfl]
        exact ih (4*q) (h'::A) N0 B.2.2

theorem h452OldPeelStripTailBudget (j : Nat) (P Q : List Nat) (LP : P.length=j+12)
    (LQ : Q.length=352) (J : 1≤j)
    (Raw : dTwoFloorDepositBudget (64*4^(j+13)-28) Q) :
    let Y := debitPrefix (6+4*peelCharge 14 P.length) Q
    ClockBudget (32*4^(j+15)+536870912)
      ((clockSweep (16*4^(j+13)-76250534)
        (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2) := by
  let c := 6+4*peelCharge 14 P.length
  let Y := debitPrefix c Q
  let A := Y++[48*4^(j+365)+2783241,64*4^(j+365)+1]
  let d := (4:Nat)^(j+13)
  let e := 16*d-76250534
  let q := 48*d-28
  have E : c+2=16*d := by
    have N : 1≤(4:Nat)^P.length := Nat.one_le_pow _ _ (by decide)
    dsimp only [c,d]
    rw [peelCharge_formula,←show P.length+1=j+13 by omega,Nat.pow_succ]
    omega
  have M : c%2=0 := by dsimp only [c]; omega
  have K : q+c+2=64*4^(j+13)-28 := by dsimp only [q,d]; omega
  have YB := h452DebitPrefixBudgetGeometric c q Q M (by rwa [K])
  have LY : Y.length=352 := by
    have L (p : Nat) (Q : List Nat) : (debitPrefix p Q).length=Q.length := by
      induction Q generalizing p with
      | nil => rfl
      | cons h Q ih => simp only [debitPrefix,List.length_cons,ih]
    dsimp only [Y]
    rw [L,LQ]
  have N0 : (4:Nat)^13≤d := Nat.pow_le_pow_right (by decide) (by omega)
  have Small : 76250534 ≤16*(4:Nat)^13 := by decide
  have D0 : 76250534≤16*d := by omega
  have Qb : q≤48*4^(j+13) := Nat.sub_le _ _
  have B : ClockBudget q A := (h452FirstPeelRightTailBudget32 j q Y LY Qb YB).1
  have EB : e+(32*d+76250506)=q := by dsimp only [e,q]; omega
  have V := clockBudgetSweep e (32*d+76250506) A (by dsimp only [e]; omega) (by rwa [EB])
  have G : (clockSweep e A).drop 2≠[] := by
    intro N
    have L := congrArg List.length N
    simp only [List.length_drop,clockSweep_length,A,List.length_append,LY,List.length_cons,List.length_nil] at L
    omega
  have T := h452ClockBudgetDropExact (32*d+76250506) 2 (clockSweep e A) G V
  change ClockBudget (32*4^(j+15)+536870912) ((clockSweep e A).drop 2)
  apply clockBudgetMono _ _ T
  have DD : 4^(j+15)=d*4^2 := by dsimp only [d]; rw [←Nat.pow_add]
  rw [DD,show (4:Nat)^2=16 by decide]
  omega

#print axioms h452OldPeelStripTailBudget
end BB6.H452
