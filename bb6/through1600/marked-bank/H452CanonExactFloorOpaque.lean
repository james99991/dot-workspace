import H452CanonRootedPayerRead
import H452CanonOtherFloorTransport
import H452ExactPostpayAbstract
import H452CanonPayerEnvelope
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
set_option linter.all false
attribute [local irreducible] rootedExitDeep fifthExactPayerAt5008 h452Normalize33Reserve

theorem rootedExitDeepBudgetExactOpaque (e : Nat → Nat) :
    ClockBudget 524287 (clockSweep 3604480 (rootedExitDeep e)) :=
  h452ExactPostpayAbstract (rootedExitDeep e) 1136
    (fifthExactPayerAt5008-16*h452Normalize33Reserve 1141)
    (rootedExitDeepBudget e) (rootedActualPayerIndex e)
    h452PayerEnvelope.1 (rootedOtherRailsFloor e)

#print axioms rootedExitDeepBudgetExactOpaque
end BB6.H452.Symbolic.CanonJoin
