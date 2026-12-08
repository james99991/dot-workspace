import MixedResetPeelStrip
namespace BB6.H452
set_option exponentiation.threshold 4096
theorem h452OlderBillDoubleReserve (j : Nat) (P Q : List Nat) (LP : P.length=j+12)
    (B : dTwoFloorDepositBudget (64*4^(j+13)-28) Q) :
    dTwoFloorDepositBudget ((48*4^(j+13)-76250534)+67108864)
      (debitPrefix (6+4*peelCharge 14 P.length) Q) := by
  let c := 6+4*peelCharge 14 P.length
  have E : c+2=16*4^(j+13) := by
    have N : 1≤(4:Nat)^P.length := Nat.one_le_pow _ _ (by decide)
    dsimp only [c]
    rw [peelCharge_formula,←show P.length+1=j+13 by omega,Nat.pow_succ]
    omega
  have M : c%2=0 := by dsimp only [c]; omega
  have K : (48*4^(j+13)-28)+c+2=64*4^(j+13)-28 := by omega
  have U := h452DebitPrefixBudgetGeometric c (48*4^(j+13)-28) Q M (by rwa [K])
  apply dTwoFloorDepositBudgetMono _ _ U
  have L : (4:Nat)^13≤4^(j+13) := Nat.pow_le_pow_right (by decide) (by omega)
  have LP0 : 76250534≤48*(4:Nat)^13 := by decide
  omega

#print axioms h452OlderBillDoubleReserve
end BB6.H452
