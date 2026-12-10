import H452CanonPostpayAbstractReach
import H452PostpayToDigitsAbstract
import H452CanonDigitBankReady
import H452PostpayTripleEntry
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.all false
attribute [local irreducible] rootedExitDeep

private theorem remainingBudget (R V : List Nat) (E : clockSweep 524272 R = V)
    (B : ClockBudget 524287 R) : ClockBudget 15 V := by
  subst V
  exact (dTwoClockBudgetSweepIff 524272 15 R (by decide)).2 B

/-- After two literal moves, the checked blank-run tape executes
the full 1,136-digit itinerary. The clock is existential here. -/
theorem blankH452ReachDigits86915 :
    ∃ n e L, MacroAt n
      ⟨.mBR,(digitLeftRun rootedFullDigits (rootedDigitInput e) L).tape,
        oddRelayFeed (digitBankRun rootedFullDigits (rootedDigitInput e))⟩ := by
  obtain ⟨n,e,H⟩ := blankH452ReachPostpay43159
  let V := rootedDigitInput e
  let R := clockSweep 3604480 (rootedExitDeep e)
  have E : clockSweep 524272 R=V :=
    clockSweep_add 3604480 524272 (rootedExitDeep e)
  have BP : ClockBudget 15 V :=
    remainingBudget R V E (rootedExitDeepBudgetExactOpaque e)
  have NE : V≠[] := by
    intro I
    have H := rootedDigitInputLength e
    change V.length=1286 at H
    rw [I] at H
    contradiction
  obtain ⟨k,J,C⟩ := h452PostpayToDigitsAbstract
    R V E NE (rootedDigitInputPaid e BP) H
  exact ⟨k,e,J,C⟩

#print axioms blankH452ReachDigits86915
end BB6.H452.Symbolic.CanonJoin
