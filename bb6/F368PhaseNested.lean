import F368PhaseDSweep
namespace BB6.F368.PhaseNested
open BB6.F368.TwoSweep
open BB6.F368.LateDoubleKClock (p pair k)
open BB6.F368.PhaseStack (marker)
set_option maxRecDepth 8192

/-- Two nested left markers and a marked turn on the right can
create the one-pair trap. Neither outer tail is inspected. -/
theorem nestedMarkerHalt (L R : Side) :
    zrun 24
      (a false (pre p (pre pair (pre p L)))
        (pre p (pre marker (push false R)))) =
      some (d1 (pre pair L) (pre p (pre marker (pre k (push false R))))) := rfl
#print axioms nestedMarkerHalt
end BB6.F368.PhaseNested
