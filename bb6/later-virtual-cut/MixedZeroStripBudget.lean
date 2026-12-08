import MixedPrefixSpend
import MixedExactSuffix
import MixedD2ToPreDonorUniform
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452OldPrefixOfSecondCutPaysStrip
    (j u v c : Nat) (A Z S R : List Nat)
    (Input : dTwoFloorDepositBudget (4*4^(j+14)+134217728) (A.drop (j+14)))
    (Exact : Z=sweepOlderPrefix (4*4^(j+14)-305002136) (A.drop (j+14)))
    (Rev : Z.reverse=u::v::S)
    (Link : ∃ h, h452O2Prefix ((v-5)/2) (dTwoPostPeelSlots (S++[c])) [u]=h::R) :
    dTwoFloorDepositBudget 536870912 (sweepOlderPrefix 1220008536 R) := by
  let k := 4*4^(j+14)-305002136
  have P : 305002136≤(4:Nat)*4^(j+14) := by
    exact Nat.le_trans (by decide : 305002136≤4*4^14)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega)))
  have S0 : k≤4*4^(j+14)+134217728 := by dsimp [k]; omega
  have Eq : 4*4^(j+14)+134217728-k=439219864 := by dsimp [k]; omega
  have D := h452PrefixDepositSpend (4*4^(j+14)+134217728) k _ S0 Input (by dsimp [k]; omega)
  change Z=sweepOlderPrefix k _ at Exact
  rw [Eq,←Exact] at D
  have E := dTwoPostPeelReverseDeposit 439219864 Z.reverse
    (by simpa only [List.reverse_reverse] using D)
  rw [Rev] at E
  have F := h452PostPeelBandPrefixSpare 439219862 u v c S E
  obtain ⟨h,J⟩ := Link
  dsimp only at F
  rw [J] at F
  have U : dTwoFloorDepositBudget 1756879448 R := F.2.2
  exact h452PrefixDepositSpend 1756879448 1220008536 R (by decide) U (by decide)

theorem h452OldStripShapePays (R U : List Nat) (LR : R.length=351)
    (B : dTwoFloorDepositBudget 536870912 R)
    (shape : U.take 350=(R.reverse.drop 1).map (fun v => (v-3)/2)) :
    ∀ (i : Nat) (I : i<U.length), i<350 → 4^(363-i)≤U[i]+1 := by
  intro i I J
  have K : 349-i<R.length := by omega
  have S := h452DepositBudgetAt 536870912 R B (349-i) K
  have P : 536870912*4^(349-i)=2*4^(363-i) := by
    have H : 363-i=14+(349-i) := by omega
    rw [H,Nat.pow_add,←Nat.mul_assoc,show (2:Nat)*4^14=536870912 by decide]
  rw [P] at S
  have IU : i<(U.take 350).length := by simp only [List.length_take]; omega
  have E := List.getElem_of_eq shape IU
  simp only [List.getElem_take,List.getElem_map,List.getElem_drop,List.getElem_reverse,List.length_reverse,LR] at E
  have F : 351-1-(1+i)=349-i := by omega
  simp only [F] at E
  omega

#print axioms h452OldPrefixOfSecondCutPaysStrip
#print axioms h452OldStripShapePays
end BB6.H452
