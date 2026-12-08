import MixedZeroStripBudget
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
theorem h452OldPrefixOfSecondCutDoubleMargins
    (j u v c h : Nat) (A Z S R : List Nat)
    (Input : dTwoFloorDepositBudget (4*4^(j+14)+268435456) (A.drop (j+14)))
    (Exact : Z=sweepOlderPrefix (4*4^(j+14)-305002136) (A.drop (j+14)))
    (Rev : Z.reverse=u::v::S)
    (Link : h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=h::R) :
    573437591≤h ∧ dTwoFloorDepositBudget 1073741824 (sweepOlderPrefix 1220008536 R) := by
  let k := 4*4^(j+14)-305002136
  have P : 305002136≤(4:Nat)*4^(j+14) := by
    exact Nat.le_trans (by decide : 305002136≤4*4^14)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega)))
  have S0 : k≤4*4^(j+14)+268435456 := by dsimp [k]; omega
  have Eq : 4*4^(j+14)+268435456-k=573437592 := by dsimp [k]; omega
  have D := h452PrefixDepositSpend (4*4^(j+14)+268435456) k _ S0 Input (by dsimp [k]; omega)
  change Z=sweepOlderPrefix k _ at Exact
  rw [Eq,←Exact] at D
  have E := dTwoPostPeelReverseDeposit 573437592 Z.reverse
    (by simpa only [List.reverse_reverse] using D)
  rw [Rev] at E
  have F := h452PostPeelBandPrefixSpare 573437590 u v c S E
  dsimp only at F
  rw [Link] at F
  have U : dTwoFloorDepositBudget 2293750360 R := F.2.2
  exact ⟨F.2.1,h452PrefixDepositSpend 2293750360 1220008536 R (by decide) U (by decide)⟩


#print axioms h452OldPrefixOfSecondCutDoubleMargins
end BB6.H452
