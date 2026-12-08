import H452NextGapRawAffine
import H452NextUpperGapEdges
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Stored odd-width reserve for the gap and for a nonterminal inherited
wall in the subsequent three-round normalization, behind 15 exposed walls. -/
def h452CombinedGapBill (j i : Nat) : Nat :=
  (3074958752+(192*4^(j-1)-4)*4^15)*4^i+1

theorem h452CombinedGapBillLE (j i : Nat) (J : 1≤j) :
    h452CombinedGapBill j i ≤ 3074958752*4^i+192*4^(j+14+i)+1 := by
  unfold h452CombinedGapBill
  rw [Nat.add_mul]
  have E : 192*4^(j-1)*4^15*4^i=192*4^(j+14+i) := by
    rw [Nat.mul_assoc 192,Nat.mul_assoc 192,←Nat.pow_add,←Nat.pow_add]
    congr 2
    omega
  have H := Nat.mul_le_mul_right (4^i) (Nat.mul_le_mul_right (4^15)
      (Nat.sub_le (192*4^(j-1)) 4))
  rw [E] at H
  omega

theorem h452CombinedRawPayer (j i raw : Nat)
    (J : 17≤j) (R : 128*4^(j+17+i)-1≤raw) :
    h452CombinedGapBill j (i+2) ≤ raw-64*4^(j+17+i)+2 := by
  have H := h452CombinedGapBillLE j (i+2) (by omega)
  rw [show j+14+(i+2)=j+16+i by omega] at H
  have E : 192*4^(j+16+i)=48*4^(j+17+i) := by
    rw [show j+17+i=j+16+i+1 by omega,Nat.pow_succ]
    calc
      _ = (48*4)*4^(j+16+i) := rfl
      _ = _ := by ac_rfl
  -- Express 192 as 48*4 before comparing the two reserve scales.
  have L : (4:Nat)^33*4^i≤4^(j+16+i) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have C : (3074958752:Nat)*16≤16*4^33 := by decide +kernel
  have D := Nat.mul_le_mul_right (4^i) C
  have F : 4^(j+17+i)=4*4^(j+16+i) := by
    rw [show j+17+i=j+16+i+1 by omega,Nat.pow_succ,Nat.mul_comm]
  rw [Nat.pow_add,show (4:Nat)^2=16 by decide,←Nat.mul_assoc,E] at H
  rw [Nat.mul_assoc] at D
  omega

theorem h452CombinedYFromPhysical (Q y : Nat)
    (Credit : 208*Q+2≤176*Q+2*y+2) : 16*Q≤y := by omega

#print axioms h452CombinedGapBillLE
#print axioms h452CombinedRawPayer
#print axioms h452CombinedYFromPhysical
end BB6.H452
