section
/-- Pull the sharply bounded leading rails back through the aged descent.
The added reserve g is intended for the short-chain input after the floor. -/
theorem dTwoFloorSharpRails (w p q g : Nat) (R U : List Nat) (N : U≠[])
    (E : clockSweep (4*(w-1)) R=p::q::U)
    (B : ClockBudget (4*(w-1)+(70156090+g*4^13)) R) :
    ∃ x y, p=2*x+70156091 ∧ q=2*y+280624361 ∧
      dTwoFloorDepositBudget (g*4^13) [2*x+1,2*y+1] ∧
      ClockBudget (1122497440+g*4^15) U := by
  let k := 70156090+g*4^13
  have P := clockBudgetSweep (4*(w-1)) k R (by omega) B
  rw [E] at P
  cases U with
  | nil => exact (N rfl).elim
  | cons u S =>
    change p%2=1 ∧ k+1≤p ∧ q%2=1 ∧ 4*k+1≤q ∧
      ClockBudget (4*(4*k)) (u::S) at P
    obtain ⟨O1,B1,O2,B2,B3⟩ := P
    dsimp only [k] at B1 B2 B3
    refine ⟨(p-70156091)/2,(q-280624361)/2,by omega,by omega,?_,?_⟩
    · simp only [dTwoFloorDepositBudget,and_true]
      repeat' apply And.intro <;> omega
    · rw [show 1122497440+g*4^15=4*(4*(70156090+g*4^13)) by omega]
      exact B3

#print axioms dTwoFloorSharpRails
end
