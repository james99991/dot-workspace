import H452CanonExactGate
namespace BB6.H452
theorem h452ClockBudgetRaisePointwise (low high : Nat) (R : List Nat)
    (B : ClockBudget low R)
    (F : ∀ i (I : i+1<R.length), high*4^i+1≤R[i]'(by omega)) :
    ClockBudget high R := by
  induction R generalizing low high with
  | nil => exact B
  | cons h R ih =>
    cases R with
    | nil => exact B
    | cons k R =>
      obtain ⟨O,_,T⟩ := (show h%2=1 ∧ low+1≤h ∧ ClockBudget (4*low) (k::R) from B)
      refine ⟨O,?_,ih (4*low) (4*high) T ?_⟩
      · simpa using F 0 (by simp)
      · intro i I
        have J : i+1+1 < (h::k::R).length := by simp only [List.length_cons] at *; omega
        have K := F (i+1) J
        simp only [List.getElem_cons_succ,Nat.pow_succ] at K
        simpa only [Nat.mul_assoc,Nat.mul_left_comm 4 high _,Nat.mul_comm 4 (4^i)] using K
#print axioms h452ClockBudgetRaisePointwise
end BB6.H452
