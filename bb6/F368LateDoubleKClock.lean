import F368AuthenticAllowed

namespace BB6.F368.LateDoubleKClock
open BB6.F368.TwoSweep
open BB6.F368.AuthenticAllowed (powWord powAppend)

set_option maxRecDepth 8192

def p : List Bool := [true,false,true]
def pair : List Bool := [false,true]
def block : List Bool := [false,true,false,true,false,true]
def k : List Bool := [false,true,true,true,false,true]
def left : List Bool := [false,true,true]
def right (m : Nat) : List Bool := p ++ powWord block m ++ pair ++ k ++ k

/-- Each load moves three pairs from the right to the left without
examining either tail. -/
theorem load (L R : Side) :
    zrun 6 (a false L (pre p (pre block R))) =
      some (a false (pre block L) (pre p R)) := rfl

private def boot16 (L : Side) : Zip := a false (pre [false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true] L) (pre [true] zeroSide)
private def boot32 (L : Side) : Zip := a true (pre [false,true,false,false,false,true,false,false,false,true,false,true,false,true,false,true] L) (pre [false,true] zeroSide)
private def boot48 (L : Side) : Zip := ⟨.f,true,pre [false,false,false,false,false,true,false,true,false,true,false,true] L,pre block zeroSide⟩

private theorem bootFirst (L : Side) :
    zrun 16 (a false L (pre (right 0) zeroSide)) = some (boot16 L) := rfl
private def boot20 (L : Side) : Zip := a true (pre [false,true,false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true] L) (pre [false] zeroSide)
private def boot24 (L : Side) : Zip := ⟨.f,true,pre [false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true] L,pre [false,true] zeroSide⟩
private def boot28 (L : Side) : Zip := a true (pre [false,true,false,false,false,true,false,true,false,true,false,true] L) (pre [true,false,true,true,false,true] zeroSide)
private theorem step16 (L : Side) : zrun 4 (boot16 L)=some (boot20 L) := rfl
private theorem bootZero : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl
private theorem step20 (L : Side) : zrun 4 (boot20 L)=some (boot24 L) := by
  have E : zrun 4 (boot20 L)=some
    ⟨.f,true,pre [false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true] L,
      push false (push true (push false zeroSide))⟩ := rfl
  rw [bootZero] at E
  exact E
private theorem step24 (L : Side) : zrun 4 (boot24 L)=some (boot28 L) := rfl
private theorem step28 (L : Side) : zrun 4 (boot28 L)=some (boot32 L) := rfl
private theorem bootSecond (L : Side) :
    zrun 16 (boot16 L) = some (boot32 L) := by
  rw [show (16 : Nat)=4+(4+(4+4)) by decide, zrunAdd,step16,Option.bind_some,
      zrunAdd,step20,Option.bind_some,zrunAdd,step24,Option.bind_some,step28]
private theorem bootThird (L : Side) :
    zrun 16 (boot32 L) = some (boot48 L) := rfl
private theorem bootLast (L : Side) :
    zrun 16 (boot48 L) = some (a true (pre block L) (pre k (pre block zeroSide))) := rfl

theorem boot (L : Side) :
    zrun 64 (a false L (pre (right 0) zeroSide)) =
      some (a true (pre block L) (pre k (pre block zeroSide))) := by
  rw [show (64 : Nat)=16+(16+(16+16)) by decide, zrunAdd,bootFirst,Option.bind_some,
      zrunAdd,bootSecond,Option.bind_some,zrunAdd,bootThird,Option.bind_some,bootLast]

theorem unload (L R : Side) :
    zrun 8 (a true (pre block L) (pre k R)) =
      some (a true L (pre k (pre k R))) := rfl

theorem cap (L R : Side) :
    zrun 5 (a true (pre left L) (pre k R)) =
      some (d1 L (pre p (pre k R))) := rfl

private theorem rightStep (m : Nat) (R : Side) :
    pre (right (m+1)) R = pre p (pre block (pre (powWord block m++pair++k++k) R)) := by
  unfold right
  rw [←powAppend block m]
  simp only [←List.append_assoc,preAppend]

private theorem loads (m : Nat) (L : Side) :
    zrun (6*m) (a false L (pre (right m) zeroSide)) =
      some (a false (pre (powWord block m) L) (pre (right 0) zeroSide)) := by
  induction m generalizing L with
  | zero => rfl
  | succ m ih =>
    rw [show 6*(m+1)=6+6*m by omega,zrunAdd,rightStep,load,Option.bind_some]
    have R : pre p (pre (powWord block m++pair++k++k) zeroSide) =
        pre (right m) zeroSide := by
      unfold right
      simp only [preAppend]
    rw [R,ih]
    simp only [powWord,preAppend]

private theorem unloads (m : Nat) (L R : Side) :
    zrun (8*m) (a true (pre (powWord block m) L) (pre k R)) =
      some (a true L (pre k (pre (powWord k m) R))) := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
    rw [show 8*(m+1)=8+8*m by omega,zrunAdd,←powAppend block m,preAppend,
        unload,Option.bind_some,ih]
    simp only [powWord,preAppend]

/-- Every member of the terminal double-K family queries undefined
D1 after exactly 77+14m defined transitions, with arbitrary old L. -/
theorem terminalStop (m : Nat) (L : Side) :
    zrun (77+14*m) (a false (pre left L) (pre (right m) zeroSide)) =
      some (d1 L (pre p (pre (powWord k (m+2)) (pre block zeroSide)))) := by
  rw [show 77+14*m=6*m+(64+(8*(m+1)+5)) by omega,zrunAdd,loads,Option.bind_some,
      zrunAdd,boot,Option.bind_some]
  rw [show pre block (pre (powWord block m) (pre left L)) =
      pre (powWord block (m+1)) (pre left L) by rw [←powAppend block m,preAppend]]
  rw [zrunAdd,unloads,Option.bind_some,cap,←powAppend k (m+1),preAppend]

#print axioms load
#print axioms boot
#print axioms unload
#print axioms cap
#print axioms terminalStop
end BB6.F368.LateDoubleKClock
