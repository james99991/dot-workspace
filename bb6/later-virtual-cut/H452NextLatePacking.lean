import H452NextGapBudget
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Reassemble the right budget without retesting any of the inherited
widths once the 15 exposed widths have been funded. -/
theorem h452LateClockBudgetAppend (q : Nat) (P R : List Nat)
    (N : R≠[]) (K : ClockBudget (q*4^P.length) R)
    (A : ∀ (i : Nat) (I : i<P.length), P[i]%2=1 ∧ q*4^i+1≤P[i]) :
    ClockBudget q (P++R) := by
  induction P generalizing q with
  | nil => simpa only [List.nil_append,List.length_nil,Nat.pow_zero,Nat.mul_one] using K
  | cons p P ih =>
    have H := A 0 (by simp)
    simp only [List.getElem_cons_zero,Nat.pow_zero,Nat.mul_one] at H
    have B : ClockBudget (4*q*4^P.length) R := by
      simpa only [List.length_cons,Nat.pow_succ,show ∀ x y : Nat, x*(y*4)=4*x*y by intros; ac_rfl] using K
    have S := ih (4*q) B (by
      intro i I
      have E := A (i+1) (by simp [I])
      simp only [List.getElem_cons_succ,Nat.pow_succ] at E
      simpa only [show ∀ x y : Nat, x*(y*4)=4*x*y by intros; ac_rfl] using E)
    cases T : P++R with
    | nil =>
      have L := congrArg List.length T
      simp only [List.length_append,List.length_nil] at L
      exact False.elim (N (List.length_eq_zero_iff.mp (by omega)))
    | cons h U =>
      change ClockBudget q (p::(P++R))
      rw [T]
      exact ⟨H.1,H.2,T ▸ S⟩

theorem h452LateInheritedClockBudget (j : Nat) (X : List Nat)
    (L : X.length=348) (B : ClockBudget 3074958752 X)
    (C : ∀ (i : Nat) (I : i+1<X.length),
      (192*4^(j-1)-4)*4^(15+i)+2≤
        (clockSweep 3074958752 X)[i]'(by rw [clockSweep_length]; omega)+1) :
    ClockBudget ((192*4^(j-1)-4)*4^15) (clockSweep 3074958752 X) := by
  let R := clockSweep 3074958752 X
  have LR : R.length=X.length := clockSweep_length _ _
  have K : ClockBudget 0 R := clockBudgetSweep 3074958752 0 X (by decide)
    (by simpa only [Nat.add_zero] using B)
  apply h452GapBudgetOfIndices _ _ (by intro Z; change R=[] at Z; simp [Z,L] at LR)
  · intro i I
    exact h452BudgetAllOdd 0 R K _ (List.getElem_mem I)
  · intro i I J
    change i+1<R.length at J
    have P := C i (by omega : i+1<X.length)
    rw [Nat.mul_assoc,←Nat.pow_add]
    omega


/-- Uniform exact preimage of the 15 exposed right guards. This is
valid even below the guard, since the paid width has positive threshold. -/
theorem h452LateExposedCreditExact (j i slot : Nat) (J : 1≤j) :
    (192*4^(j-1)-4)*4^i+2≤2*slot+4-4*4^i ↔
      48*4^(j+i)≤2*slot+2 := by
  have E : (48:Nat)*4^(j+i)=192*4^(j-1)*4^i := by
    have H : (4:Nat)^j=4^(j-1)*4 := by
      calc
        _ = 4^((j-1)+1) := congrArg (fun n : Nat => (4:Nat)^n) (by omega)
        _ = _ := Nat.pow_succ 4 _
    rw [Nat.pow_add,H]
    show (48:Nat)*(4^(j-1)*4*4^i)=(48*4)*4^(j-1)*4^i
    ac_rfl
  have Pos : 1≤(4:Nat)^(j-1) := Nat.one_le_pow _ _ (by decide)
  have Mul := Nat.mul_le_mul_right ((4:Nat)^i) (by omega : 4≤192*4^(j-1))
  rw [E,Nat.sub_mul]
  omega

#print axioms h452LateExposedCreditExact
#print axioms h452LateClockBudgetAppend
#print axioms h452LateInheritedClockBudget
end BB6.H452
