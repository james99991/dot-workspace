import F368PhaseParser
namespace BB6.F368.PhaseGap

open BB6.F368.TwoSweep
open BB6.F368.LateDoubleKClock (p pair block k left cap)
open BB6.F368.EvenPackets (tag loadPacket turn unloadBank unloadPair)
open BB6.F368.PhaseParser (entry pendingPair)
open BB6.F368.KLeadingPhase (loadPairs loadPair)
open BB6.F368.AuthenticAllowed (powWord powAppend)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem zeroPad : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl
private theorem splitAtZero (R : Side) (H : R 0=false) : push false (pop R)=R := by
  rw [←H]
  exact (split1 R).symm
private theorem addFront (x : List Bool) (n : Nat) (R : Side) :
    pre (powWord x (n+1)) R=pre x (pre (powWord x n) R) := by
  rw [←powAppend x n,preAppend]

theorem drainGap (g : Nat) (L R : Side) (H : R 0=false) :
    zrun (12*g) (a true (pre pair (pre tag (pre (powWord pair g) L))) R) =
      some (a true (pre pair (pre tag L)) (pre (powWord pair g) R)) := by
  induction g generalizing R with
  | zero => rfl
  | succ g ih =>
    have E := pendingPair (pre (powWord pair g) L) (pop R)
    rw [splitAtZero R H] at E
    rw [show 12*(g+1)=12+12*g by omega,zrunAdd,addFront,E,Option.bind_some,ih _ rfl]
    rw [show powWord pair (g+1)=powWord pair g++pair from rfl,preAppend]

private theorem loadBanks (m : Nat) (L R : Side) :
    zrun (6*m) (a false L (push true (pre (powWord block m) R))) =
      some (a false (pre (powWord block m) L) (push true R)) := by
  induction m generalizing L with
  | zero => rfl
  | succ m ih =>
    rw [show 6*(m+1)=6+6*m by omega,zrunAdd,addFront,
      BB6.F368.EvenPackets.loadBank,Option.bind_some,ih]
    rw [show powWord block (m+1)=powWord block m++block from rfl,preAppend]

private theorem drainBanks (m : Nat) (L R : Side) (H : R 0=false) :
    zrun (8*m) (a true (pre pair (pre pair (pre (powWord block m) L))) R) =
      some (a true (pre pair (pre pair L)) (pre (powWord k m) R)) := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
    have E := unloadBank (pre pair (pre pair (pre (powWord block m) L))) (pop R)
    rw [splitAtZero R H] at E
    have X : pre block (pre pair (pre pair (pre (powWord block m) L))) =
        pre pair (pre pair (pre block (pre (powWord block m) L))) := rfl
    rw [X] at E
    rw [show 8*(m+1)=8+8*m by omega,zrunAdd,addFront,E,Option.bind_some,ih _ rfl]
    rw [show powWord k (m+1)=powWord k m++k from rfl,preAppend]

def rightInput (m g : Nat) : List Bool := p++powWord block m++pair++k++powWord pair g++k

private theorem rightZero (g : Nat) : pre (powWord pair g) zeroSide 0=false := by
  cases g with
  | zero => rfl
  | succ g => rw [addFront]; rfl

theorem gapClock (m g : Nat) (L : Side) :
    zrun (77+14*m+14*g) (a false (pre left L) (pre (rightInput m g) zeroSide)) =
      some (d1 L (pre p (pre (powWord k (m+2)) (pre block (pre (powWord pair g) zeroSide))))) := by
  let R := pre (powWord pair g) zeroSide
  have P := unloadPair (pre pair (pre (powWord block m) (pre pair (pre left L)))) (pop R)
  rw [splitAtZero R (rightZero g)] at P
  have Z (i : Nat) : pre (powWord k i) (pre k (pre block R)) 0=false := by
    cases i with
    | zero => rfl
    | succ i => rw [addFront]; rfl
  have U := unloadBank (pre left L) (pop (pre (powWord k m) (pre k (pre block R))))
  rw [splitAtZero _ (Z m)] at U
  change zrun 8 (a true (pre pair (pre pair (pre pair (pre left L))))
    (pre (powWord k m) (pre k (pre block R)))) = _ at U
  rw [show 77+14*m+14*g=2+(6*m+(2+(6+(2*g+(6+(4+(12*g+(44+(8*m+(8+5)))))))))) by omega,
    rightInput]
  simp only [preAppend]
  rw [zrunAdd,entry,Option.bind_some,zrunAdd,loadBanks,Option.bind_some,
    zrunAdd,loadPair,Option.bind_some,zrunAdd,loadPacket,Option.bind_some,
    zrunAdd,loadPairs,Option.bind_some,zrunAdd,loadPacket,Option.bind_some,
    zrunAdd,turn,Option.bind_some,zeroPad,zrunAdd,drainGap _ _ _ rfl,
    Option.bind_some,zrunAdd,P,Option.bind_some,zrunAdd,drainBanks _ _ _ rfl,
    Option.bind_some,zrunAdd,U,Option.bind_some,cap]
  rw [←powAppend k (m+1),preAppend,
      show powWord k (m+1)=powWord k m++k from rfl,preAppend]

#print axioms gapClock
end BB6.F368.PhaseGap
