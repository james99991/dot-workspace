import H452CanonDigitBankReady
import H452FullDigitSingleMark
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.all false

/-- This tape coordinate is exact even if all unrelated blank surpluses
are still symbolic. It is an algebraic identity, not a reachability assertion. -/
theorem rootedDigitEndpointHead (e : Nat → Nat) :
    (digitBankRun rootedFullDigits (clockSweep 4128752 (rootedExitDeep e)))[0]?=some 9 := by
  let R := rootedExitDeep e
  have K : 1136+1<R.length := by
    change 1136+1<(rootedExitDeep e).length
    rw [rootedExitDeepLength]
    decide
  have V : 1136+1<(clockSweep 4128752 R).length := by simpa only [clockSweep_length] using K
  have T := h452ClockSweepInterior 4128752 1136 R K
  have E : R[1136]? = some (fifthExactPayerAt5008-16*h452Normalize33Reserve 1141) :=
    rootedActualPayerIndex e
  rw [E] at T
  exact h452FullDigitsExactExposedWidth _ V T
#print axioms rootedDigitEndpointHead
end BB6.H452.Symbolic.CanonJoin
