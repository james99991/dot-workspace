import H452CanonRootedResidual
import H452RootedPostpayEdge
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def rootedAfterPostpay115 (e : Nat → Nat) : Config :=
  ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,16821225364)::(.Z,0)::(.W,0)::(.Z,0)::(.W,9370833340)::(.Z,0)::(.W,0)::(.Z,0)::(.W,418867620)::(.Z,0)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,165993788227)::(.O,1)::(.W,7061924697)::(.O,1)::(.W,88361990829)::(.O,1)::(.W,593950881789)::(.O,1)::(.W,3337860951357)::(.O,1)::(.W,17199719252541)::(corePack (clockSweep 507904 (clockSweep 3604480 (rootedExitDeep e))))⟩


private theorem budgetNonempty (b : Nat) (R : List Nat) (B : ClockBudget b R) : R≠[] := by
  intro E
  subst R
  exact B

theorem blankH452ReachPostpay42911 :
    ∃ k e, MacroAt k (rootedAfterPostpay115 e) := by
  obtain ⟨n,e,t,_,_,H⟩ := blankH452ThroughCanonical42796
  let R := clockSweep 3604480 (rootedExitDeep e)
  have B : ClockBudget 507904 R := rootedExitDeepBudget e
  have C := h452RootedPostpay115 R (budgetNonempty 507904 R B) B
    (by simpa only [h452NormalizeClockSweepZero,R,rootedExitDeep] using H)
  exact ⟨_,e,C⟩
#print axioms blankH452ReachPostpay42911
end BB6.H452.Symbolic.CanonJoin
