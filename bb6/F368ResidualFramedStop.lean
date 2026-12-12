import F368TwoSweep

namespace BB6.F368.ResidualFramedStop
open BB6.F368.TwoSweep
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def leftBits : List Bool := [false,true,true]
def rightBits : List Bool := [true,false,true,false,true,true,false,true]
def rightOut : List Bool := [true,false,true,false,true,true,true,false,true,false,true]

/-- The transition trace touches only the displayed finite frame.
The left and right tails are arbitrary, not assumed zero. -/
theorem framedStop (L R : Side) :
    zrun 19 (a false (pre leftBits L) (pre rightBits R)) =
      some (d1 L (pre rightOut R)) := rfl

theorem noTwenty (L R : Side) :
    zrun 20 (a false (pre leftBits L) (pre rightBits R)) = none := by
  rw [show (20 : Nat)=19+1 by decide,zrunAdd,framedStop,Option.bind_some]
  rfl


def coldLeft : List Bool := [false,false,false,true,true]
def coldRight : List Bool := [true,false,true,false,true,true,true,false,true,false,false]
def coldOut : List Bool := [true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false]

/-- An A1 halt behind a different finite frame. The final two zero
cells on the right are essential to this precise clock. -/
theorem coldFramedStop (L R : Side) :
    zrun 63 (a true (pre coldLeft L) (pre coldRight R)) =
      some (d1 L (pre coldOut R)) := rfl

theorem noSixtyFour (L R : Side) :
    zrun 64 (a true (pre coldLeft L) (pre coldRight R)) = none := by
  rw [show (64 : Nat)=63+1 by decide,zrunAdd,coldFramedStop,Option.bind_some]
  rfl

#print axioms coldFramedStop
#print axioms noSixtyFour
#print axioms framedStop
#print axioms noTwenty
end BB6.F368.ResidualFramedStop
