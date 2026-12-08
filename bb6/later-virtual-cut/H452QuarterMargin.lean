import Lean
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

/-- A quarter credit measured above the physical two-cell baseline.
The division-free notation is equivalent to flooring 4(w−2)/D. -/
def h452QuarterCredit (q d w : Nat) : Prop :=
  q * 4^d ≤ 4*(w-2)

theorem h452QuarterCreditFloor (q d w : Nat) :
    h452QuarterCredit q d w ↔ q ≤ 4*(w-2)/4^d := by
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<(4:Nat)))).symm

theorem h452QuarterCreditAtPositiveDepth (q d w : Nat) (Q : 0<q) :
    h452QuarterCredit q (d+1) w ↔ q*4^d+2≤w := by
  unfold h452QuarterCredit
  rw [Nat.pow_succ]
  have E : q*(4^d*4)=4*(q*4^d) := by ac_rfl
  rw [E]
  have K : 0<q*4^d := Nat.mul_pos Q (Nat.pow_pos (by decide))
  omega

theorem h452F4OldPhysicalQuarter (h k w : Nat)
    (H : 381≤h) (K : k≤347)
    (Guard : h452QuarterCredit 13 (h-k) w) :
    3*4^(h-k)+8589934596≤w+76250534*4^(347-k) := by
  let d := h-k-1
  have F : h-k=d+1 := by dsimp [d]; omega
  have O : 4^(h-k)=4*4^d := by rw [F,Nat.pow_succ,Nat.mul_comm]
  rw [F,h452QuarterCreditAtPositiveDepth _ _ _ (by decide)] at Guard
  have Huge : 8589934594≤(4:Nat)^d := Nat.le_trans
    (by decide +kernel : 8589934594≤4^17) (Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega))
  rw [O]
  omega

theorem h452F4NewPhysicalQuarter (h k w : Nat)
    (H : 381≤h) (K : k≤363)
    (Guard : h452QuarterCredit 15 (h-k) w) :
    7*4^(h-k)/2+8589934596≤w := by
  let d := h-k-1
  have F : h-k=d+1 := by dsimp [d]; omega
  have O : 4^(h-k)=4*4^d := by rw [F,Nat.pow_succ,Nat.mul_comm]
  rw [F,h452QuarterCreditAtPositiveDepth _ _ _ (by decide)] at Guard
  have Huge : 8589934594≤(4:Nat)^d := Nat.le_trans
    (by decide +kernel : 8589934594≤4^17) (Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega))
  rw [O]
  omega

theorem h452ThinPhysicalQuarterDeep (d w : Nat)
    (D : 15≤d) (Guard : h452QuarterCredit 15 d w) :
    7*4^d/2+67108868≤w := by
  let b := d-1
  have F : d=b+1 := by dsimp [b]; omega
  have O : 4^d=4*4^b := by rw [F,Nat.pow_succ,Nat.mul_comm]
  rw [F,h452QuarterCreditAtPositiveDepth _ _ _ (by decide)] at Guard
  have Huge : 67108866≤(4:Nat)^b := Nat.le_trans
    (by decide +kernel : 67108866≤4^14) (Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega))
  rw [O]
  omega

#print axioms h452F4OldPhysicalQuarter
#print axioms h452F4NewPhysicalQuarter
#print axioms h452ThinPhysicalQuarterDeep
end BB6.H452
