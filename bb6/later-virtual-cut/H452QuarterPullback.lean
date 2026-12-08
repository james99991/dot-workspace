import H452QuarterMargin
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452F4OldPhysicalToCalibrated
    (j r w c : Nat) (J : 17≤j) (R : r≤3)
    (Credit : h452QuarterCredit 13 (j+17+r) w)
    (Transport : w-(736*4^(j+13+r)+3)≤c) :
    32*4^(j+13+r)+8589934595≤c := by
  let i := j+13+r
  have P : j+17+r=(i+3)+1 := by dsimp [i]; omega
  rw [P,h452QuarterCreditAtPositiveDepth _ _ _ (by decide)] at Credit
  rw [Nat.pow_add,show (4:Nat)^3=64 by decide,←Nat.mul_assoc] at Credit
  change w-(736*4^i+3)≤c at Transport
  change 32*4^i+8589934595≤c
  have K : 8589934596≤64*(4:Nat)^i := by
    exact Nat.le_trans (by decide +kernel : 8589934596≤64*4^30)
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide) (by dsimp [i]; omega)))
  omega

theorem h452F4NewPhysicalToCalibrated
    (j i w c : Nat) (J : 17≤j) (I : j-2≤i)
    (Credit : h452QuarterCredit 15 (i+3) w)
    (Transport : w-(192*4^i+1)≤c) :
    32*4^i+8589934595≤c := by
  have H : i+3=(i+2)+1 := rfl
  rw [H,h452QuarterCreditAtPositiveDepth _ _ _ (by decide)] at Credit
  rw [Nat.pow_add,show (4:Nat)^2=16 by decide,←Nat.mul_assoc] at Credit
  have K : 8589934594≤16*(4:Nat)^i :=
    Nat.le_trans (by decide +kernel : 8589934594≤16*4^15)
      (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

/-- This addresses exactly the 19 extra F4 widths. The two transports are
separate machine-specific obligations; the marked coordinate is not read. -/
theorem h452F4WindowOfPhysicalQuarters
    (j : Nat) (w cs : Nat → Nat) (J : 17≤j)
    (OldCredit : ∀ k, 344≤k → k≤347 → h452QuarterCredit 13 (j+364-k) (w k))
    (NewCredit : ∀ k, 349≤k → k≤363 → h452QuarterCredit 15 (j+364-k) (w k))
    (OldTransport : ∀ r≤3, w (347-r)-(736*4^(j+13+r)+3)≤cs (j+13+r))
    (NewTransport : ∀ i, j-2≤i → i≤j+12 → w (j+361-i)-(192*4^i+1)≤cs i) :
    ∀ i, j-2≤i → i≤j+16 → 32*4^i+8589934595≤cs i := by
  intro i I M
  by_cases K : i≤j+12
  · have C := NewCredit (j+361-i) (by omega) (by omega)
    rw [show j+364-(j+361-i)=i+3 by omega] at C
    exact h452F4NewPhysicalToCalibrated j i _ _ J I C (NewTransport i I K)
  · let r := i-(j+13)
    have R : r≤3 := by dsimp [r]; omega
    have E : i=j+13+r := by dsimp [r]; omega
    have C := OldCredit (347-r) (by omega) (by omega)
    rw [show j+364-(347-r)=j+17+r by omega] at C
    rw [E]
    exact h452F4OldPhysicalToCalibrated j r _ _ J R C (OldTransport r R)

#print axioms h452F4WindowOfPhysicalQuarters
end BB6.H452
