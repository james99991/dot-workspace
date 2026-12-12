import F368ResidualFramedStop

namespace BB6.F368.ThirdResidualFrame
open BB6.F368.TwoSweep
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def leftBits : List Bool := [false,false,false,true,true]
def rightBits : List Bool := [true,false,true,false,true,false,true,false,true,true,false]
def rightOut : List Bool := [true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false]

theorem framedStop33 (L R : Side) :
    zrun 33 (a false (pre leftBits L) (pre rightBits R)) =
      some (d1 L (pre rightOut R)) := rfl

theorem noThirtyFour (L R : Side) :
    zrun 34 (a false (pre leftBits L) (pre rightBits R)) = none := by
  rw [show (34 : Nat)=33+1 by decide,zrunAdd,framedStop33,Option.bind_some]
  rfl

#print axioms framedStop33
#print axioms noThirtyFour
end BB6.F368.ThirdResidualFrame
