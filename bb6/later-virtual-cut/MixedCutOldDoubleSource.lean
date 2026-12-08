import MixedInheritedCutAt
import MixedD2ToPreDonorUniform
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452CutOldStripSourceDouble (l x y a b c d u : Nat) (V W : List Nat)
    (Len : V.length=l+352) (WL : V.length=W.length+1) (L0 : 1≤l)
    (Def : W=((dTwoFloorDepositSweep 16 V).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0])
    (New : ClockBudget (32*4^l+268435456) ((V.drop l)++[x]))
    (Tail : let A := h452NormalizeCutOld y a b c d W
      ∀ (i : Nat) (I : i<A.length), l+349≤i →
        A[i]%2=1 ∧ (4*4^l+268435456)*4^(i-l)+1≤A[i]) :
    dTwoFloorDepositBudget (4*4^l+268435456) ((h452NormalizeCutOld y a b c d W).drop l) := by
  let A := h452NormalizeCutOld y a b c d W
  have LA : A.length=V.length := by dsimp only [A]; rw [h452NormalizeCutOldLength,WL]
  change dTwoFloorDepositBudget (4*4^l+268435456) (A.drop l)
  have D := ((dTwoFloorBudgetPrefix (32*4^l+268435456) (V.drop l) [x] (by simp)).1 New).1
  apply h452UniformToDeposit _ 0 _
  apply h452UniformDepositFromIndex
  intro r I
  have IL : l+r<A.length := by simp only [List.length_drop] at I; omega
  by_cases b0 : 349≤r
  · have K := Tail (l+r) IL (by omega)
    simp only [List.getElem_drop,Nat.zero_add]
    simpa only [Nat.add_sub_cancel_left] using K
  · have K : r<(V.drop l).length := by simp only [List.length_drop] at I ⊢; omega
    have H := h452DepositBudgetAt (32*4^l+268435456) (V.drop l) D r K
    simp only [List.getElem_drop] at H
    have CA : 4^(l+r)=4^l*4^r := Nat.pow_add 4 _ _
    have Py : 32*4^(l+r)+1≤V[l+r]'(by omega) := by
      have E : (32*4^l+268435456)*4^r=32*4^(l+r)+268435456*4^r := by
        rw [Nat.add_mul,CA,Nat.mul_assoc]
      rw [E] at H
      omega
    have Z := h452InheritedCutAt y a b c d u V W (l+r) WL (by omega) (by omega) Def H.1 Py
    simp only [List.getElem_drop,Nat.zero_add]
    change A[l+r]'IL=V[l+r]'(by omega)-28*4^(l+r) at Z
    rw [Z,CA]
    have Even : (28*(4^l*4^r))%2=0 := by omega
    rw [Nat.add_mul,Nat.mul_assoc] at H
    rw [Nat.add_mul,Nat.mul_assoc]
    omega

#print axioms h452CutOldStripSourceDouble
end BB6.H452
