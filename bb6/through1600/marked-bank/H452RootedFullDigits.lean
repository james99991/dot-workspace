import H452DigitPointwise
import H452DigitPrefixDebit
import H452DigitPrefixClock
import H452RootedTriplePayerArithmetic
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rootedMixedDigits : List Nat :=
    "2133002333332310233231111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111103103011220".toList.map (fun x => x.toNat - '0'.toNat)

def rootedFullDigits : List Nat := List.replicate 769 3 ++ rootedMixedDigits

theorem rootedFullDigitsLength : rootedFullDigits.length=1136 := by decide +kernel

theorem rootedFullDigitsBound : ∀ m ∈ rootedFullDigits, m≤3 := by
  have B : rootedFullDigits.all (fun m => decide (m≤3)) = true := by decide +kernel
  intro m H
  exact of_decide_eq_true ((List.all_eq_true.mp B) m H)

theorem rootedFullDigitsMarkResidual :
    rootedTriplePayer = 16*digitPrefixValue rootedFullDigits + 9 := by decide +kernel

theorem rootedFullDigitsMarkPaid : digitClosedFloor rootedFullDigits 1136≤rootedTriplePayer := by
  have E := h452DigitRemainingPrefix rootedFullDigits 0
  rw [rootedFullDigitsLength] at E
  simp only [Nat.add_zero,Nat.pow_zero,Nat.mul_one] at E
  rw [E,rootedFullDigitsMarkResidual]
  omega

theorem rootedFullDigitCallCount :
    digitLiteralTime rootedFullDigits + rootedFullDigits.sum = 43754 := by decide +kernel

#print axioms rootedFullDigitsBound
#print axioms rootedFullDigitsMarkResidual
#print axioms rootedFullDigitsMarkPaid
#print axioms rootedFullDigitCallCount
end BB6.H452
