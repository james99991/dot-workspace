import F368LateDoubleKClock

namespace BB6.F368.LateDoubleKTrailing
open BB6.F368.TwoSweep
open BB6.F368.AuthenticAllowed (powWord powAppend)
open BB6.F368.LateDoubleKClock (p pair block k left right)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def pad16 : List Bool :=
  [false,false,false,true,false,true,false,false,false,true,false,true,false,true,false,true]
def pad20 : List Bool := pair ++ pad16
def pad32 : List Bool :=
  [false,true,false,false,false,true,false,false,false,true,false,true,false,true,false,true]
def pad48 : List Bool :=
  [false,false,false,false,false,true,false,true,false,true,false,true]

private theorem enter (L R : Side) :
    zrun 16 (a false L (pre (right 0) R)) =
       some (a false (pre pad16 L) (push true R)) := rfl

private theorem loadTail (L R : Side) :
    zrun 6 (a false L (push true (pre block R))) =
      some (a false (pre block L) (push true R)) := rfl

private theorem loadTails (n : Nat) (L R : Side) :
    zrun (6*n) (a false L (push true (pre (powWord block n) R))) =
      some (a false (pre (powWord block n) L) (push true R)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have E : pre (powWord block (n+1)) R=pre block (pre (powWord block n) R) := by
      rw [←powAppend block n,preAppend]
    rw [show 6*(n+1)=6+6*n by omega,zrunAdd,E,loadTail,Option.bind_some,ih]
    simp only [powWord,preAppend]

private theorem turn (L : Side) :
    zrun 4 (a false L (push true zeroSide)) =
       some (a true (pre pair L) (push false zeroSide)) := rfl

private theorem sliceLeft (n : Nat) :
    pair++powWord block n=powWord block n++pair := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pair++(powWord block n++block)=(powWord block n++block)++pair
    rw [←List.append_assoc pair,ih,List.append_assoc,List.append_assoc]
    rfl

private theorem unloadTail (L R : Side) :
    zrun 8 (a true (pre block L) (push false R)) =
      some (a true L (pre k (push false R))) := rfl

private theorem unloadTails (n : Nat) (L R : Side) (H : R 0=false) :
    zrun (8*n) (a true (pre (powWord block n) L) R) =
      some (a true L (pre (powWord k n) R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have E : push false (pop R)=R := by
      rw [← H]
      exact (split1 R).symm
    have U : zrun 8 (a true (pre block (pre (powWord block n) L)) R) =
      some (a true (pre (powWord block n) L) (pre k R)) := by
      simpa only [E] using unloadTail (pre (powWord block n) L) (pop R)
    rw [show 8*(n+1)=8+8*n by omega,zrunAdd,←powAppend block n,preAppend,U,
        Option.bind_some,ih (pre k R) (by rfl)]
    simp only [powWord,preAppend]

private def st24 (L R : Side) := (⟨.f,true,pre pad16 L,pre [false,true] (push false R)⟩ : Zip)
private def st28 (L R : Side) :=
  a true (pre [false,true,false,false,false,true,false,true,false,true,false,true] L)
    (pre [true,false,true,true,false,true] (push false R))
private def st32 (L R : Side) := a true (pre pad32 L) (pre [false,true] (push false R))
private def st48 (L R : Side) := (⟨.f,true,pre pad48 L,pre block (push false R)⟩ : Zip)

private theorem next24 (L R : Side) :
    zrun 4 (a true (pre pad20 L) (push false R))=some (st24 L R) := rfl
private theorem next28 (L R : Side) : zrun 4 (st24 L R)=some (st28 L R) := rfl
private theorem next32 (L R : Side) : zrun 4 (st28 L R)=some (st32 L R) := rfl
private theorem next48 (L R : Side) : zrun 16 (st32 L R)=some (st48 L R) := rfl
private theorem next64 (L R : Side) : zrun 16 (st48 L R)=
    some (a true (pre block L) (pre k (pre block (push false R)))) := rfl

theorem finishBoot (L R : Side) (H : R 0=false) :
    zrun 44 (a true (pre pad20 L) R) =
      some (a true (pre block L) (pre k (pre block R))) := by
  have E : push false (pop R)=R := by
    rw [← H]
    exact (split1 R).symm
  have F : zrun 44 (a true (pre pad20 L) (push false (pop R))) =
    some (a true (pre block L) (pre k (pre block (push false (pop R))))) := by
    rw [show (44 : Nat)=4+(4+(4+(16+16))) by decide,zrunAdd,next24,Option.bind_some,
      zrunAdd,next28,Option.bind_some,zrunAdd,next32,Option.bind_some,
      zrunAdd,next48,Option.bind_some,next64]
  simpa only [E] using F

private theorem zeroPad : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl

theorem bootTail (n : Nat) (L : Side) :
    zrun (64+14*n) (a false L (pre (right 0) (pre (powWord block n) zeroSide))) =
      some (a true (pre block L) (pre k (pre block (pre (powWord k n) zeroSide)))) := by
  have S : pre pair (pre (powWord block n) (pre pad16 L)) =
      pre (powWord block n) (pre pad20 L) := by
    rw [←preAppend,sliceLeft,preAppend]
    simp [pad20,preAppend]
  rw [show 64+14*n=16+(6*n+(4+(8*n+44))) by omega,zrunAdd,enter,Option.bind_some,
    zrunAdd,loadTails,Option.bind_some,zrunAdd,turn,Option.bind_some,S,zeroPad,
    zrunAdd,unloadTails _ _ _ (by rfl),Option.bind_some]
  apply finishBoot
  cases n with
  | zero => rfl
  | succ n => rw [←powAppend k n,preAppend]; rfl

private theorem loadLeftBlocks (m : Nat) (L R : Side) :
    zrun (6*m) (a false L (pre (right m) R)) =
      some (a false (pre (powWord block m) L) (pre (right 0) R)) := by
  induction m generalizing L with
  | zero => rfl
  | succ m ih =>
    have E : pre (right (m+1)) R=pre p (pre block (pre (powWord block m++pair++k++k) R)) := by
      unfold right
      rw [←powAppend block m]
      simp only [←List.append_assoc,preAppend]
    rw [show 6*(m+1)=6+6*m by omega,zrunAdd,E,LateDoubleKClock.load,Option.bind_some]
    have F : pre p (pre (powWord block m++pair++k++k) R)=pre (right m) R := by
      unfold right
      simp only [preAppend]
    rw [F,ih]
    simp only [powWord,preAppend]

/-- Both packet counts are arbitrary. No assertion about which
 of these prepared inputs are reachable is made by this theorem. -/
theorem trailingStop (m t : Nat) (L : Side) :
    zrun (77+14*m+14*t)
      (a false (pre left L) (pre (right m) (pre (powWord block t) zeroSide))) =
    some (d1 L (pre p (pre (powWord k (m+2))
      (pre block (pre (powWord k t) zeroSide))))) := by
  rw [show 77+14*m+14*t=6*m+((64+14*t)+(8*(m+1)+5)) by omega,
    zrunAdd,loadLeftBlocks,Option.bind_some,zrunAdd,bootTail,Option.bind_some]
  rw [show pre block (pre (powWord block m) (pre left L)) =
        pre (powWord block (m+1)) (pre left L) by rw [←powAppend block m,preAppend]]
  have E (R : Side) : pre (powWord k (m+1)) (pre k R)=pre k (pre (powWord k (m+1)) R) := by
    rw [←preAppend,←powWord,←powAppend k (m+1),preAppend]
  rw [zrunAdd,unloadTails _ _ _ (by rfl),Option.bind_some,E,LateDoubleKClock.cap,
    ←powAppend k (m+1),preAppend]

#print axioms trailingStop
#print axioms bootTail
end BB6.F368.LateDoubleKTrailing
