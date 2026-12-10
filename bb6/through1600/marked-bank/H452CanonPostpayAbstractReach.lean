import H452CanonRootedResidualNextFast
import H452PostpayAbstractReach
import H452CanonExactFloorOpaque
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def rootedAfterPostpay363 (e : Nat → Nat) : Config :=
  postpay363Exit (clockSweep 3604480 (rootedExitDeep e))

theorem blankH452ReachPostpay43159 :
    ∃ k e, MacroAt k (rootedAfterPostpay363 e) := by
  obtain ⟨n,e,t,_,_,H⟩ := blankH452ThroughCanonical42796
  let R := clockSweep 3604480 (rootedExitDeep e)
  have HI : ∃ n, MacroAt n (postpay363Entry R) :=
    ⟨_,by simpa only [h452NormalizeClockSweepZero,postpay363Entry,R,rootedExitDeep] using H⟩
  obtain ⟨k,C⟩ := h452Postpay363ReachAbstract R (rootedExitDeepNonempty e)
    (rootedExitDeepBudgetExactOpaque e) HI
  exact ⟨k,e,C⟩

#print axioms blankH452ReachPostpay43159
end BB6.H452.Symbolic.CanonJoin
