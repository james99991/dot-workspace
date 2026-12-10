import H452CanonRootedResidualNextFast
import H452RootedPostpayRefined
import H452CanonExactFloorOpaque
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def rootedAfterPostpay363 (e : Nat → Nat) : Config :=
  ⟨.mAR,(.O,0)::(.W,17199719248450)::(.O,1)::(.W,3337860950334)::(.Z,0)::(.W,0)::(.Z,0)::(.W,593950881532)::(.Z,0)::(.W,0)::(.Z,0)::(.W,88361990764)::(.Z,0)::(.W,0)::(.Z,0)::(.W,7061924680)::(.Z,0)::(.W,0)::(.Z,0)::(.W,165993788222)::(.Z,0)::(.W,0)::(.Z,0)::(.W,16821225362)::(.Z,0)::(.W,0)::(.Z,0)::(.W,9370833340)::(.Z,0)::(.W,0)::(.Z,0)::(.W,418867620)::(.Z,0)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(corePack (clockSweep 524272 (clockSweep 3604480 (rootedExitDeep e))))⟩

/-- The actual blank run passes the full guarded 363-call relay.
The macro clock is existential in this lightweight wrapper. -/
theorem blankH452ReachPostpay43159 :
    ∃ k e, MacroAt k (rootedAfterPostpay363 e) := by
  obtain ⟨n,e,t,_,_,H⟩ := blankH452ThroughCanonical42796
  let R := clockSweep 3604480 (rootedExitDeep e)
  have C := h452RootedPostpay363 R (rootedExitDeepNonempty e) (rootedExitDeepBudgetExactOpaque e)
    (by simpa only [h452NormalizeClockSweepZero,R,rootedExitDeep] using H)
  exact ⟨_,e,C⟩

#print axioms blankH452ReachPostpay43159
end BB6.H452.Symbolic.CanonJoin
