import H452NextGapCombined
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

/-- Raw reads 4 and 3 supply the first two retired walls respectively,
provided the strip/startup identifies those walls with the exact payer
formulas. This pays both the gap and the three normalization rounds. -/
theorem h452GapFirstCombinedRaw (j i r raw cut slot wall : Nat)
    (J : 17≤j) (I : i≤1) (IR : r+i=4)
    (Raw : 128*4^(j+13+r)-1≤raw)
    (Cut : cut=raw-60*4^(j+13+r)+76250534*4^r+2)
    (Slot : slot=(cut-4*4^(j+13+r)-3)/2)
    (Wall : 2*slot-4880034173≤wall) :
    h452CombinedGapBill j i≤wall := by
  let D := (4:Nat)^(j+13+r)
  have D0 : (4:Nat)^33≤D := Nat.pow_le_pow_right (by decide) (by omega)
  have E : 4^(j+14+i+1)≤D := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at E
  have EM := Nat.mul_le_mul_left 48 E
  rw [show ∀ x : Nat, 48*(x*4)=192*x by intro x; omega] at EM
  have L : (4:Nat)^i≤4 := Nat.pow_le_pow_right (by decide) I
  have LD := Nat.mul_le_mul_left 3074958752 L
  have C : (3074958752:Nat)*4+4880034173+4≤16*4^33 := by decide +kernel
  have C0 := Nat.mul_le_mul_left 16 D0
  have H := h452CombinedGapBillLE j i (by omega)
  change 128*D-1≤raw at Raw
  change cut=raw-60*D+76250534*4^r+2 at Cut
  change slot=(cut-4*D-3)/2 at Slot
  omega

#print axioms h452GapFirstCombinedRaw
end BB6.H452
