import H452DigitClosedPrepay
namespace BB6.H452
set_option maxHeartbeats 1500000

theorem h452DigitPlanFromPointwise (ms : List Nat) (d b : Nat) (R : List Nat)
    (B : ClockBudget b R)
    (F : ∀ i (I : i+1<R.length), digitClosedFloor ms (d+i)≤R[i]'(by omega)) :
    digitClosedPlan ms d R := by
  induction R generalizing d b with
  | nil => exact B
  | cons h R ih =>
    cases R with
    | nil => exact B
    | cons w R =>
      obtain ⟨O,_,T⟩ := (show h%2=1 ∧ b+1≤h ∧ ClockBudget (4*b) (w::R) from B)
      refine ⟨O,?_,ih (d+1) (4*b) T ?_⟩
      · simpa using F 0 (by simp)
      · intro i I
        have J : i+1+1<(h::w::R).length := by simp only [List.length_cons] at *; omega
        have G := F (i+1) J
        have E : d+1+i=d+(i+1) := by omega
        rw [E]
        exact G

theorem h452DigitFloorEasy (ms : List Nat) (d : Nat) (M : ∀ m ∈ ms, m≤3) :
    digitClosedFloor ms d ≤ 16*4^d+3 := by
  induction ms generalizing d with
  | nil => simp [digitClosedFloor]
  | cons m ms ih =>
    cases d with
    | zero => change 19≤19; decide
    | succ d =>
      have A : m≤3 := M m (by simp)
      have B := ih d (fun m hm => M m (List.mem_cons_of_mem _ hm))
      have C := Nat.mul_le_mul_right (4^d) (show 16*m≤48 by omega)
      change 16*m*4^d+digitClosedFloor ms d ≤ 16*4^(d+1)+3
      rw [Nat.pow_succ]
      omega

#print axioms h452DigitPlanFromPointwise
#print axioms h452DigitFloorEasy
end BB6.H452
