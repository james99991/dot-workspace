import MixedZeroStripBudget
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
theorem h452OldStripShapePaysDouble (R U : List Nat) (LR : R.length=351)
    (B : dTwoFloorDepositBudget 1073741824 R)
    (shape : U.take 350=(R.reverse.drop 1).map (fun v => (v-3)/2)) :
    ∀ (i : Nat) (I : i<U.length), i<350 → 2*4^(363-i)≤U[i]+1 := by
  intro i I J
  have K : 349-i<R.length := by omega
  have S := h452DepositBudgetAt 1073741824 R B (349-i) K
  have P : 1073741824*4^(349-i)=4*4^(363-i) := by
    have H : 363-i=14+(349-i) := by omega
    rw [H,Nat.pow_add,←Nat.mul_assoc,show (4:Nat)*4^14=1073741824 by decide]
  rw [P] at S
  have IU : i<(U.take 350).length := by simp only [List.length_take]; omega
  have E := List.getElem_of_eq shape IU
  simp only [List.getElem_take,List.getElem_map,List.getElem_drop,List.getElem_reverse,List.length_reverse,LR] at E
  have F : 351-1-(1+i)=349-i := by omega
  simp only [F] at E
  omega

#print axioms h452OldStripShapePaysDouble
end BB6.H452
