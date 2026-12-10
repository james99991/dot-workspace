import H452RootedPostpayRefined
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.all false

def postpay363Entry (R : List Nat) : Config := ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,418867623)::(.O,1)::(.W,9370833349)::(.O,1)::(.W,16821225395)::(.O,1)::(.W,165993788351)::(.O,1)::(.W,7061925193)::(.O,1)::(.W,88361992813)::(.O,1)::(.W,593950889725)::(.O,1)::(.W,3337860983101)::(.O,1)::(.W,17199719379517)::(corePack (clockSweep 0 R))⟩
def postpay363Exit (R : List Nat) : Config := ⟨.mAR,(.O,0)::(.W,17199719248450)::(.O,1)::(.W,3337860950334)::(.Z,0)::(.W,0)::(.Z,0)::(.W,593950881532)::(.Z,0)::(.W,0)::(.Z,0)::(.W,88361990764)::(.Z,0)::(.W,0)::(.Z,0)::(.W,7061924680)::(.Z,0)::(.W,0)::(.Z,0)::(.W,165993788222)::(.Z,0)::(.W,0)::(.Z,0)::(.W,16821225362)::(.Z,0)::(.W,0)::(.Z,0)::(.W,9370833340)::(.Z,0)::(.W,0)::(.Z,0)::(.W,418867620)::(.Z,0)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(corePack (clockSweep 524272 R))⟩

/-- Forget the huge clock expression before joining to a rooted
bank, so the wrapper never evaluates individual core durations. -/
theorem h452Postpay363ReachAbstract (R : List Nat)
    (N : R≠[]) (B : ClockBudget 524287 R) (H : ∃ n, MacroAt n (postpay363Entry R)) :
    ∃ k, MacroAt k (postpay363Exit R) := by
  obtain ⟨n,Q⟩ := H
  exact ⟨_,h452RootedPostpay363 R N B Q⟩

#print axioms h452Postpay363ReachAbstract
end BB6.H452
