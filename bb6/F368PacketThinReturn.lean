import F368EvenPackets

namespace BB6.F368.PacketThinReturn
open BB6.F368.TwoSweep
open BB6.F368.AuthenticAllowed (powWord powAppend)
open BB6.F368.LateDoubleKClock (p pair block k)
open BB6.F368.EvenPackets

set_option maxRecDepth 8192
theorem seamMove (L R : Side) :
    zrun 12 (a true (pre pair L) (pre seam R)) =
      some (a true L (pre seam (pre pair R))) := rfl

theorem drainNewBank (L R : Side) :
    zrun 36 (a true (pre block L) (pre seam R)) =
      some (a true L (pre seam (pre block R))) := by
  change zrun 36 (a true (pre pair (pre pair (pre pair L))) (pre seam R)) =
    some (a true L (pre seam (pre pair (pre pair (pre pair R)))))
  rw [show (36:Nat)=12+(12+12) by decide,zrunAdd,seamMove,Option.bind_some,zrunAdd,
    seamMove,Option.bind_some,seamMove]

/-- At the end of the born bank's first three thin returns the old
left side has been restored exactly. -/
theorem oddThinReturn (j : Nat) (fs : List Factor) (L : Side) :
    zrun (58+42*j+excess fs)
      (a false L (pre p (pre pair (pre (powWord block j)
        (pre k (pre (inWord fs) zeroSide)))))) =
    some (a true L (pre seam (pre (powWord block (j+1)) (pre (outWord fs) zeroSide)))) := by
  rw [show 58+42*j+excess fs=(22+42*j+excess fs)+36 by omega,zrunAdd,oddBridge,Option.bind_some,
    drainNewBank,←preAppend block,←powAppend block j]

theorem emptyRestart (R : Side) :
    zrun 12 (a true zeroSide (pre seam R)) =
      some (a false zeroSide (pre seam (pre pair R))) := rfl

theorem emptyTransfer (R : Side) :
    zrun 19 (a false zeroSide (pre seam (pre pair R))) =
      some (a false zeroSide (pre p (pre k (pre pair (pre pair R))))) := rfl

/-- An empty old left tape drives the odd packet branch back to a
wide A0 entrance with an empty left tape, including both thin exits. -/
theorem oddEmptyWide (j : Nat) (fs : List Factor) :
    zrun (89+42*j+excess fs)
      (a false zeroSide (pre p (pre pair (pre (powWord block j)
        (pre k (pre (inWord fs) zeroSide)))))) =
    some (a false zeroSide (pre p (pre k (pre pair (pre pair
      (pre (powWord block (j+1)) (pre (outWord fs) zeroSide))))))) := by
  rw [show 89+42*j+excess fs=(58+42*j+excess fs)+(12+19) by omega,zrunAdd,oddThinReturn,
    Option.bind_some,zrunAdd,emptyRestart,Option.bind_some,emptyTransfer]

#print axioms oddEmptyWide
#print axioms oddThinReturn
end BB6.F368.PacketThinReturn
