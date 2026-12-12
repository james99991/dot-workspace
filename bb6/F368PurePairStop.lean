import F368LateDoubleKClock

namespace BB6.F368.PurePairStop
open BB6.F368.TwoSweep
open BB6.F368.AuthenticAllowed (powWord powAppend)
open BB6.F368.LateDoubleKClock (p pair block k left load unload cap)

set_option maxRecDepth 8192

theorem loads (m : Nat) (L R : Side) :
    zrun (6*m) (a false L (pre p (pre (powWord block m) R))) =
      some (a false (pre (powWord block m) L) (pre p R)) := by
  induction m generalizing L with
  | zero => rfl
  | succ m ih =>
    rw [show 6*(m+1)=6+6*m by omega,zrunAdd,←powAppend block m,preAppend,
        load,Option.bind_some,ih]
    rw [←preAppend,←powWord,←powAppend block m,preAppend]

theorem unloads (m : Nat) (L R : Side) :
    zrun (8*m) (a true (pre (powWord block m) L) (pre k R)) =
      some (a true L (pre k (pre (powWord k m) R))) := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
    rw [show 8*(m+1)=8+8*m by omega,zrunAdd,←powAppend block m,preAppend,
        unload,Option.bind_some,ih]
    simp only [powWord,preAppend]

private theorem zeroPad : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl

private theorem enter (L R : Side) :
    zrun 10 (a false L (pre p (pre pair (pre [false,false,false] R)))) =
      some (d0 (pre block L) (pre [false,false] R)) := rfl

private theorem discharge (L R : Side) :
    zrun 6 (d0 (pre block L) R) = some (a true L (pre k R)) := rfl

theorem boot (L : Side) :
    zrun 16 (a false L (pre p (pre pair zeroSide))) = some (a true L (pre k zeroSide)) := by
  have P2 : pre [false,false] zeroSide=zeroSide := by
    change push false (push false zeroSide)=zeroSide
    rw [zeroPad,zeroPad]
  have P3 : pre [false,false,false] zeroSide=zeroSide := by
    change push false (pre [false,false] zeroSide)=zeroSide
    rw [P2,zeroPad]
  have E := enter L zeroSide
  rw [P2,P3] at E
  rw [show (16:Nat)=10+6 by decide,zrunAdd,E,Option.bind_some]
  exact discharge _ _

/-- A pure pair bank leaves the entire older left suffix untouched
when its three-cell cap queries undefined D1. -/
theorem halt (m : Nat) (L : Side) :
    zrun (21+14*m) (a false (pre left L) (pre p (pre (powWord block m) (pre pair zeroSide)))) =
      some (d1 L (pre p (pre (powWord k (m+1)) zeroSide))) := by
  rw [show 21+14*m=6*m+(16+(8*m+5)) by omega,zrunAdd,loads,Option.bind_some,
      zrunAdd,boot,Option.bind_some,zrunAdd,unloads,Option.bind_some,cap,
      ←powAppend k m,preAppend]

#print axioms halt
end BB6.F368.PurePairStop
