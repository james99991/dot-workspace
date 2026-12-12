import F368ResidualFramedStop

namespace BB6.F368.MoreStopFrames
open BB6.F368.TwoSweep
set_option maxRecDepth 8192

-- The previous sufficient right frame for the 19-move stop can
-- be shortened by one cell; the old eighth bit is not read.
def left19 : List Bool := [false,true,true]
def right19 : List Bool := [true,false,true,false,true,true,false]
def right21 : List Bool := [true,false,true,false,true,false,true,true,false]
def out19And21 : List Bool := [true,false,true,false,true,true,true,false,true,false]
def right35 : List Bool := [true,false,true,false,true,false,true,false,true,false,true,false,false]
def out35 : List Bool := [true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false]

theorem shortFramedStop19 (L R : Side) :
    zrun 19 (a false (pre left19 L) (pre right19 R)) =
     some (d1 L (pre out19And21 R)) := rfl

theorem framedStop21 (L R : Side) :
    zrun 21 (a false (push true L) (pre right21 R)) =
     some (d1 L (pre out19And21 R)) := rfl

theorem framedStop35 (L R : Side) :
    zrun 35 (a false (pre left19 L) (pre right35 R)) =
     some (d1 L (pre out35 R)) := rfl

#print axioms shortFramedStop19
#print axioms framedStop21
#print axioms framedStop35
end BB6.F368.MoreStopFrames
