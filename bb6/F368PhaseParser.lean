import F368KLeadingPhase

namespace BB6.F368.PhaseParser
open BB6.F368.TwoSweep
open BB6.F368.LateDoubleKClock (p pair block k left cap)
open BB6.F368.EvenPackets (tag loadPacket turn unloadBank unloadPair)
open BB6.F368.KLeadingPhase (loadPair)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem entry (L R : Side) :
    zrun 2 (a false L (pre p R)) = some (a false (pre pair L) (push true R)) := rfl
theorem relaunch (L R : Side) :
    zrun 5 (a true (pre tag L) (push false R)) =
      some (a false (pre p L) (pre p (push false R))) := rfl
theorem pendingPair (L R : Side) :
    zrun 12 (a true (pre pair (pre tag (pre pair L))) (push false R)) =
      some (a true (pre pair (pre tag L)) (pre pair (push false R))) := rfl
theorem singleTag (L R : Side) :
    zrun 10 (a true (pre pair (pre pair (pre tag L))) (push false R)) =
      some (a true (pre pair (pre pair L)) (pre k (push false R))) := rfl

private theorem splitAtZero (R : Side) (H : R 0=false) : push false (pop R)=R := by
  rw [←H]
  exact (split1 R).symm
private theorem zeroPad : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl

inductive Packet where
  | bank | tagged
  deriving DecidableEq

def wire : Packet → List Bool
  | .bank => block
  | .tagged => k
def loaded : Packet → List Bool
  | .bank => block
  | .tagged => tag

def bankWire (w : List Packet) : List Bool := w.flatMap wire
def stack (w : List Packet) : List Bool := w.flatMap loaded
def delay : List Packet → Nat
  | [] => 0
  | .bank::w => 14+delay w
  | .tagged::w => 16+delay w
def inputWord (w : List Packet) : List Bool := p++bankWire w++pair
def putK (n : Nat) (R : Side) : Side := pre (BB6.F368.AuthenticAllowed.powWord k n) R

theorem loadBankWord (w : List Packet) (L R : Side) :
    zrun (6*w.length) (a false L (push true (pre (bankWire w) R))) =
      some (a false (pre (stack w.reverse) L) (push true R)) := by
  induction w generalizing L with
  | nil => rfl
  | cons f w ih =>
    have E : stack (w.reverse++[f])=stack w.reverse++loaded f := by
      simp [stack,List.flatMap_append]
    have Kt : zrun 6 (a false L (push true (pre (wire f) (pre (bankWire w) R)))) =
          some (a false (pre (loaded f) L) (push true (pre (bankWire w) R))) := by
      cases f <;> rfl
    rw [List.length_cons,show 6*(w.length+1)=6+6*w.length by omega,
      zrunAdd,show bankWire (f::w)=wire f++bankWire w from rfl,preAppend,Kt,Option.bind_some,ih,
      List.reverse_cons,E,preAppend]

private theorem bankAtTwo (L R : Side) (H : R 0=false) :
    zrun 8 (a true (pre pair (pre pair (pre block L))) R) =
      some (a true (pre pair (pre pair L)) (pre k R)) := by
  have E := unloadBank (pre pair (pre pair L)) (pop R)
  rw [splitAtZero R H] at E
  exact E

def drainTime : List Packet → Nat
  | [] => 0
  | .bank::w => 8+drainTime w
  | .tagged::w => 10+drainTime w

theorem drainAtTwo (w : List Packet) (L R : Side) (H : R 0=false) :
    zrun (drainTime w) (a true (pre pair (pre pair (pre (stack w) L))) R) =
      some (a true (pre pair (pre pair L)) (putK w.length R)) := by
  induction w generalizing R with
  | nil => rfl
  | cons f w ih =>
    have E := singleTag (pre (stack w) L) (pop R)
    rw [splitAtZero R H] at E
    have Hk : pre k R 0=false := rfl
    have J : putK (w.length+1) R=putK w.length (pre k R) := by
      unfold putK
      rw [show BB6.F368.AuthenticAllowed.powWord k (w.length+1)=
        BB6.F368.AuthenticAllowed.powWord k w.length++k from rfl,preAppend]
    cases f with
    | bank =>
      rw [drainTime,zrunAdd,show stack (Packet.bank::w)=loaded Packet.bank++stack w from rfl,preAppend,loaded,bankAtTwo _ _ H,
        Option.bind_some,ih _ Hk,List.length_cons,J]
    | tagged =>
      rw [drainTime,zrunAdd,show stack (Packet.tagged::w)=loaded Packet.tagged++stack w from rfl,preAppend,loaded,E,
        Option.bind_some,ih _ Hk,List.length_cons,J]

private theorem costs (w : List Packet) :
    6*w.length+drainTime w.reverse=delay w := by
  have A (u v : List Packet) : drainTime (u++v)=drainTime u+drainTime v := by
    induction u with
    | nil => simp [drainTime]
    | cons f u ih => cases f <;> simp [drainTime,ih,Nat.add_assoc]
  induction w with
  | nil => rfl
  | cons f w ih =>
    rw [List.reverse_cons,A,List.length_cons]
    cases f <;> simp [delay,drainTime] <;> omega

theorem singleTagWordHalt (w : List Packet) (L : Side) :
    zrun (21+delay w) (a false (pre left L) (pre (inputWord w) zeroSide)) =
      some (d1 L (pre p (putK (w.length+1) zeroSide))) := by
  have D := costs w
  have U := unloadBank (pre left L) (pop (putK w.length zeroSide))
  have Z (n : Nat) : putK n zeroSide 0=false := by
    cases n with
    | zero => rfl
    | succ n => unfold putK; rw [← BB6.F368.AuthenticAllowed.powAppend k n,preAppend]; rfl
  rw [splitAtZero _ (Z w.length)] at U
  rw [show 21+delay w=2+(6*w.length+(2+(4+(drainTime w.reverse+(8+5))))) by omega,
    inputWord,preAppend,preAppend,zrunAdd,entry,Option.bind_some,zrunAdd,
    loadBankWord,Option.bind_some,zrunAdd,loadPair,Option.bind_some,zrunAdd,turn,
    Option.bind_some,zeroPad,zrunAdd,drainAtTwo _ _ _ rfl,Option.bind_some,zrunAdd]
  change zrun 8 (a true (pre block (pre left L)) (putK w.reverse.length zeroSide)) >>= _ = _
  rw [List.length_reverse,U]
  change zrun 5 (a true (pre left L) (pre k (putK w.length zeroSide))) = _
  rw [cap]
  congr 2
  unfold putK
  rw [← BB6.F368.AuthenticAllowed.powAppend k w.length,preAppend]

inductive Token where
  | plain | tagged
  deriving DecidableEq

def tokenWire : Token → List Bool
  | .plain => pair
  | .tagged => k
def tokenLoad : Token → List Bool
  | .plain => pair
  | .tagged => tag
def tapeWord (w : List Token) : List Bool := w.flatMap tokenWire
def loadedWord (w : List Token) : List Bool := w.flatMap tokenLoad
def sweepTime : List Token → Nat
  | [] => 0
  | .plain::w => 2+sweepTime w
  | .tagged::w => 6+sweepTime w

theorem loadTapeWord (w : List Token) (L R : Side) :
    zrun (sweepTime w) (a false L (push true (pre (tapeWord w) R))) =
      some (a false (pre (loadedWord w.reverse) L) (push true R)) := by
  induction w generalizing L with
  | nil => rfl
  | cons f w ih =>
    have E : loadedWord (w.reverse++[f])=loadedWord w.reverse++tokenLoad f := by
      simp [loadedWord,List.flatMap_append]
    rw [show tapeWord (f::w)=tokenWire f++tapeWord w from rfl,preAppend,
      List.reverse_cons,E,preAppend]
    cases f with
    | plain => rw [sweepTime,zrunAdd,tokenWire,loadPair,Option.bind_some,ih,tokenLoad]
    | tagged => rw [sweepTime,zrunAdd,tokenWire,loadPacket,Option.bind_some,ih,tokenLoad]

inductive Phase where
  | zero | one | two | pending
  deriving DecidableEq

def front : Phase → Side → Side
  | .zero,L => L
  | .one,L => pre pair L
  | .two,L => pre pair (pre pair L)
  | .pending,L => pre pair (pre tag L)

def add (n : Nat) (r : Nat × Zip) : Nat × Zip := (n+r.1,r.2)

/-- The input tokens here are in drain (reverse-of-load) order.
Stop at the first relaunch, or at the boundary with the older left tape. -/
def drain : List Token → Phase → Side → Side → Nat × Zip
  | [],.zero,L,R => (0,a true (pre pair L) R)
  | [],.one,L,R => (0,a true (pre pair (pre pair L)) R)
  | [],.two,L,R => (8,a true L (pre k R))
  | [],.pending,L,R => (0,a true (pre pair (pre tag (pre pair L))) R)
  | .plain::w,.zero,L,R => drain w .one L R
  | .plain::w,.one,L,R => drain w .two L R
  | .plain::w,.two,L,R => add 8 (drain w .zero L (pre k R))
  | .plain::w,.pending,L,R => add 12 (drain w .pending L (pre pair R))
  | .tagged::w,.zero,L,R => (5,a false (pre p (pre (loadedWord w) (pre pair L))) (pre p R))
  | .tagged::w,.one,L,R => drain w .pending L R
  | .tagged::w,.two,L,R => add 10 (drain w .two L (pre k R))
  | .tagged::w,.pending,L,R => add 44 (drain w .one L (pre k (pre block R)))

theorem drainExact (w : List Token) (ph : Phase) (L R : Side) (H : R 0=false) :
    zrun (drain w ph L R).1
      (a true (front ph (pre (loadedWord w) (pre pair L))) R) =
      some (drain w ph L R).2 := by
  induction w generalizing ph R <;>
    (have B (L' : Side) := unloadBank L' (pop R)
     have J (L' : Side) := relaunch L' (pop R)
     have T (L' : Side) := singleTag L' (pop R)
     have P (L' : Side) := pendingPair L' (pop R)
     have C (L' : Side) := unloadPair L' (pop R)
     rw [splitAtZero R H] at B J T P C)
  case nil =>
    cases ph <;> simp only [drain,front,loadedWord,List.flatMap_nil,pre] at * <;> try rfl
    exact B L
  case cons f w ih =>
    have E : loadedWord (f::w)=tokenLoad f++loadedWord w := rfl
    rw [E,preAppend]
    cases f with
    | plain =>
      cases ph with
      | zero => exact ih .one R H
      | one => exact ih .two R H
      | two =>
        simp only [drain,add,front,tokenLoad]
        have E' := B (pre (loadedWord w) (pre pair L))
        change zrun 8 (a true (pre pair (pre pair (pre pair (pre (loadedWord w) (pre pair L))))) R) = _ at E'
        rw [zrunAdd,E',Option.bind_some]
        exact ih .zero (pre k R) rfl
      | pending =>
        simp only [drain,add,front,tokenLoad]
        rw [zrunAdd,P,Option.bind_some]
        exact ih .pending (pre pair R) rfl
    | tagged =>
      cases ph with
      | zero => exact J _
      | one => exact ih .pending R H
      | two =>
        simp only [drain,add,front,tokenLoad]
        rw [zrunAdd,T,Option.bind_some]
        exact ih .two (pre k R) rfl
      | pending =>
        simp only [drain,add,front,tokenLoad]
        rw [zrunAdd,C,Option.bind_some]
        exact ih .one (pre k (pre block R)) rfl

theorem everyPacketWord (w : List Token) (L : Side) :
    zrun (6+sweepTime w+(drain w.reverse .one L zeroSide).1)
      (a false L (pre p (pre (tapeWord w) zeroSide))) =
      some (drain w.reverse .one L zeroSide).2 := by
  rw [show 6+sweepTime w+(drain w.reverse .one L zeroSide).1=
      2+(sweepTime w+(4+(drain w.reverse .one L zeroSide).1)) by omega,
    zrunAdd,entry,Option.bind_some,zrunAdd,loadTapeWord,Option.bind_some,
    zrunAdd,turn,Option.bind_some,zeroPad]
  exact drainExact _ _ _ _ rfl

/-- Accepts exactly the parser branches that finish by exposing the older
left side at A1. A relaunch is not a rejection of future halting. -/
def capPhase : List Token → Phase → Bool
  | [],.two => true
  | [],_ => false
  | .plain::w,.zero => capPhase w .one
  | .plain::w,.one => capPhase w .two
  | .plain::w,.two => capPhase w .zero
  | .plain::w,.pending => capPhase w .pending
  | .tagged::_,.zero => false
  | .tagged::w,.one => capPhase w .pending
  | .tagged::w,.two => capPhase w .two
  | .tagged::w,.pending => capPhase w .one

theorem capShape (w : List Token) (ph : Phase) (L R : Side) (H : capPhase w ph=true) :
    ∃ S, (drain w ph L R).2=a true L (pre k S) := by
  induction w generalizing ph R with
  | nil => cases ph <;> simp_all [capPhase,drain] <;> exact ⟨R,rfl⟩
  | cons f w ih => cases f <;> cases ph <;> simp_all [capPhase,drain,add]

theorem everyCapWordHalt (w : List Token) (L : Side) (H : capPhase w.reverse .one=true) :
    ∃ R, zrun (11+sweepTime w+(drain w.reverse .one (pre left L) zeroSide).1)
        (a false (pre left L) (pre p (pre (tapeWord w) zeroSide))) = some (d1 L R) := by
  obtain ⟨S,E⟩ := capShape w.reverse .one (pre left L) zeroSide H
  refine ⟨pre p (pre k S),?_⟩
  rw [show 11+sweepTime w+(drain w.reverse .one (pre left L) zeroSide).1 =
      (6+sweepTime w+(drain w.reverse .one (pre left L) zeroSide).1)+5 by omega,
    zrunAdd,everyPacketWord,E,Option.bind_some,cap]

#print axioms everyCapWordHalt
#print axioms everyPacketWord
#print axioms singleTag
#print axioms pendingPair
#print axioms relaunch
#print axioms singleTagWordHalt
end BB6.F368.PhaseParser
