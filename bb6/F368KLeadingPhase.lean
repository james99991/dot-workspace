import F368KLeading

namespace BB6.F368.KLeadingPhase
open BB6.F368.TwoSweep
open BB6.F368.AuthenticAllowed (powWord powAppend)
open BB6.F368.LateDoubleKClock (p pair block k)
open BB6.F368.EvenPackets
open BB6.F368.KLeading (baseMany loadTags)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def input (n r : Nat) (L R : Side) :=
  a false L (pre p (pre (powWord k (n+1)) (pre (powWord pair r) R)))

def base (n r : Nat) (L : Side) := pre (powWord pair r) (baseMany n L)

private theorem start (L R : Side) :
    zrun 8 (a false L (pre p (pre k R))) =
      some (a false (pre tag (pre pair L)) (push true R)) := rfl

theorem loadPair (L R : Side) :
    zrun 2 (a false L (push true (pre pair R))) =
      some (a false (pre pair L) (push true R)) := rfl

theorem loadPairs (r : Nat) (L R : Side) :
    zrun (2*r) (a false L (push true (pre (powWord pair r) R))) =
      some (a false (pre (powWord pair r) L) (push true R)) := by
  induction r generalizing L with
  | zero => rfl
  | succ r ih =>
    rw [show 2*(r+1)=2+2*r by omega,zrunAdd,←powAppend pair r,preAppend,
      loadPair,Option.bind_some,ih]
    rw [←preAppend (powWord pair r) pair L,
      ←(show powWord pair (r+1)=powWord pair r++pair from rfl),←powAppend pair r]

theorem enter (n r : Nat) (L R : Side) :
    zrun (8+6*n+2*r) (input n r L R) =
      some (a false (base n r L) (push true R)) := by
  rw [show 8+6*n+2*r=8+(6*n+2*r) by omega,input,←powAppend k n,preAppend,
    zrunAdd,start,Option.bind_some,zrunAdd,loadTags,Option.bind_some,loadPairs]
  simp only [base,baseMany,powWord,preAppend]

private theorem zeroPad : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl

theorem rawEven (n r : Nat) (fs : List Factor) (L : Side) :
    zrun (12+6*n+2*r+excess fs) (input n r L (pre (inWord fs) zeroSide)) =
      some (a true (pre pair (base n r L)) (pre (outWord fs) zeroSide)) := by
  have E := costs fs
  rw [show 12+6*n+2*r+excess fs=(8+6*n+2*r)+(loadTime fs+(4+unloadTime fs)) by omega,
    zrunAdd,enter,Option.bind_some,zrunAdd,loadWord,Option.bind_some,zrunAdd,turn,
    Option.bind_some,zeroPad,unloadWord fs _ _ rfl]

private theorem loadBanks (j : Nat) (L R : Side) :
    zrun (6*j) (a false L (push true (pre (powWord block j) R))) =
      some (a false (pre (powWord block j) L) (push true R)) := by
  induction j generalizing L with
  | zero => rfl
  | succ j ih =>
    rw [show 6*(j+1)=6+6*j by omega,zrunAdd,←powAppend block j,preAppend,
      loadBank,Option.bind_some,ih]
    rw [←preAppend (powWord block j) block L,
      ←(show powWord block (j+1)=powWord block j++block from rfl),←powAppend block j]

private theorem splitAtZero (R : Side) (H : R 0=false) : push false (pop R)=R := by
  rw [←H]
  exact (split1 R).symm

private theorem unloadGaps (j : Nat) (L R : Side) (H : R 0=false) :
    zrun (36*j) (a true (pre pair (pre tag (pre (powWord block j) L))) R) =
      some (a true (pre pair (pre tag L)) (pre (powWord block j) R)) := by
  induction j generalizing R with
  | zero => rfl
  | succ j ih =>
    have U := unloadGap (pre (powWord block j) L) (pop R)
    rw [splitAtZero R H] at U
    rw [show 36*(j+1)=36+36*j by omega,zrunAdd,←powAppend block j,preAppend,U,
      Option.bind_some,ih (pre block R) (by rfl)]
    rw [←preAppend (powWord block j) block R,
      ←(show powWord block (j+1)=powWord block j++block from rfl),←powAppend block j]

theorem rawOdd (n r j : Nat) (fs : List Factor) (L : Side) :
    zrun (18+6*n+2*r+42*j+excess fs)
      (input n r L (pre (powWord block j) (pre k (pre (inWord fs) zeroSide)))) =
      some (a true (pre pair (pre tag (base n r L)))
        (pre (powWord block j) (pre (outWord fs) zeroSide))) := by
  have E := costs fs
  rw [show 18+6*n+2*r+42*j+excess fs=
      (8+6*n+2*r)+(6*j+(6+(loadTime fs+(4+(unloadTime fs+36*j))))) by omega,
    zrunAdd,enter,Option.bind_some,zrunAdd,loadBanks,Option.bind_some,zrunAdd,
    loadPacket,Option.bind_some,zrunAdd,loadWord,Option.bind_some,zrunAdd,turn,
    Option.bind_some,zeroPad,zrunAdd,unloadWord fs _ _ rfl,Option.bind_some]
  exact unloadGaps j _ _ (outZero fs _ rfl)

def pairPacket : List Bool := k++block

private theorem nextTwo (m : Nat) :
    powWord tag (2*(m+1))=tag++tag++powWord tag (2*m) := by
  rw [show 2*(m+1)=2*m+1+1 by omega,←powAppend tag (2*m+1),←powAppend tag (2*m)]
  simp only [List.append_assoc]

theorem drainTagPairs (m : Nat) (L R : Side) (H : R 0=false) :
    zrun (44*m) (a true (pre pair (pre (powWord tag (2*m)) L)) R) =
      some (a true (pre pair L) (pre (powWord pairPacket m) R)) := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
    have U := unloadPair (pre (powWord tag (2*m)) L) (pop R)
    rw [splitAtZero R H] at U
    have V : pre pairPacket R=pre k (pre block R) := preAppend _ _ _
    rw [show 44*(m+1)=44+44*m by omega,zrunAdd,nextTwo,preAppend,preAppend,U,
      Option.bind_some,←V,ih (pre pairPacket R) (by rfl)]
    simp only [powWord,preAppend]

/-- At offset zero and with an even number of leading K packets,
their tags can be unloaded in pairs without consulting either old tail. -/
theorem zeroPhaseEvenEven (m : Nat) (fs : List Factor) (L : Side) :
    zrun (62+56*m+excess fs) (input (2*m+1) 0 L (pre (inWord fs) zeroSide)) =
      some (a true (pre pair (pre pair L)) (pre (powWord pairPacket (m+1)) (pre (outWord fs) zeroSide))) := by
  rw [show 62+56*m+excess fs=(12+6*(2*m+1)+2*0+excess fs)+44*(m+1) by omega,
    zrunAdd,rawEven,Option.bind_some]
  change zrun (44*(m+1)) (a true (pre pair (pre (powWord tag (2*m+1+1)) (pre pair L)))
    (pre (outWord fs) zeroSide))=_
  rw [show 2*m+1+1=2*(m+1) by omega,drainTagPairs _ _ _ (outZero fs _ rfl)]

theorem zeroPhaseOddOdd (m j : Nat) (fs : List Factor) (L : Side) :
    zrun (62+56*m+42*j+excess fs) (input (2*m) 0 L
        (pre (powWord block j) (pre k (pre (inWord fs) zeroSide)))) =
      some (a true (pre pair (pre pair L))
        (pre (powWord pairPacket (m+1)) (pre (powWord block j) (pre (outWord fs) zeroSide)))) := by
  have Z : pre (powWord block j) (pre (outWord fs) zeroSide) 0=false := by
    cases j with
    | zero => exact outZero fs _ rfl
    | succ j => rw [←powAppend block j,preAppend]; rfl
  rw [show 62+56*m+42*j+excess fs=(18+6*(2*m)+2*0+42*j+excess fs)+44*(m+1) by omega,
    zrunAdd,rawOdd,Option.bind_some]
  change zrun (44*(m+1)) (a true (pre pair
    (pre tag (pre (powWord tag (2*m+1)) (pre pair L))))
    (pre (powWord block j) (pre (outWord fs) zeroSide)))=_
  rw [←preAppend tag, powAppend tag (2*m+1), show 2*m+1+1=2*(m+1) by omega,
    drainTagPairs _ _ _ Z]

#print axioms zeroPhaseEvenEven
#print axioms zeroPhaseOddOdd
#print axioms rawEven
#print axioms rawOdd
end BB6.F368.KLeadingPhase
