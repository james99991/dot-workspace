import H452TripleClosedPrepay
namespace BB6.H452
set_option maxHeartbeats 1500000
/-- Use a pointwise width estimate instead of enumerating the original tape. -/
theorem h452TriplePlanFromPointwise (k d b : Nat) (R : List Nat)
    (B : ClockBudget b R)
    (F : ∀ i (I : i+1<R.length), tripleClosedFloor k (d+i)≤R[i]'(by omega)) :
    tripleClosedPlan k d R := by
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

theorem h452TripleFloorEasy (k i : Nat) :
    tripleClosedFloor k i ≤ 19*4^i+1 := by
  unfold tripleClosedFloor
  have P : 0<(4:Nat)^i := Nat.pow_pos (by decide)
  have Q : 4^i - 4^(i-k) ≤ (4:Nat)^i := Nat.sub_le ..
  split <;> omega
#print axioms h452TriplePlanFromPointwise
#print axioms h452TripleFloorEasy
end BB6.H452
