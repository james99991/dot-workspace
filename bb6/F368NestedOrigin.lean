import F368PhaseNested
import F368PhaseParser

namespace BB6.F368.NestedOrigin
open BB6.F368.TwoSweep
open BB6.F368.LateDoubleKClock (p pair block k)
open BB6.F368.PhaseStack (marker)
open BB6.F368.EvenPackets (tag unloadBank turn loadPacket)
open BB6.F368.PhaseParser (Packet delay drainTime stack bankWire inputWord putK loadBankWord drainAtTwo entry)
open BB6.F368.KLeadingPhase (loadPairs loadPair)
open BB6.F368.AuthenticAllowed (powWord powAppend)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem thinEnter (L R : Side) :
    zrun 8 (a true (pre pair (pre tag L)) (push false R)) =
      some (a true (pre pair L) (pre p (pre p (push false R)))) := rfl
theorem thinPair (L R : Side) :
    zrun 12 (a true (pre pair L) (pre p (pre p R))) =
      some (a true L (pre p (pre p (pre pair R)))) := rfl
theorem thinTag (L R : Side) :
    zrun 12 (a true (pre tag L) (pre p (pre p R))) =
      some (a false (pre pair (pre pair L)) (pre p (pre p (pre pair R)))) := rfl
theorem thinBank (L R : Side) :
    zrun 33 (a false (pre (powWord pair 7) (pre tag (pre tag L))) (pre p (pre p R))) =
      some (a false (pre p (pre tag L)) (pre p (pre (powWord k 3) (pre pair R)))) := rfl
theorem makeMarked (L R : Side) :
    zrun 10 (a true (pre p (pre tag L)) (pre k R)) =
      some (a false (pre p L) (pre p (pre marker (pre k R)))) := rfl

private theorem zeroPad : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl
private theorem splitAtZero (R : Side) (H : R 0=false) : push false (pop R)=R := by
  rw [←H]
  exact (split1 R).symm
private theorem addFront (x : List Bool) (n : Nat) (R : Side) :
    pre (powWord x (n+1)) R=pre x (pre (powWord x n) R) := by
  rw [←powAppend x n,preAppend]
private theorem putZero (n : Nat) : putK n zeroSide 0=false := by
  cases n with
  | zero => rfl
  | succ n => unfold putK; rw [addFront]; rfl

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

theorem bare (w : List Packet) (L : Side) :
    zrun (16+delay w) (a false L (pre (inputWord w) zeroSide)) =
      some (a true L (putK (w.length+1) zeroSide)) := by
  have D := costs w
  have U := unloadBank L (pop (putK w.length zeroSide))
  rw [splitAtZero _ (putZero w.length)] at U
  change zrun 8 (a true (pre pair (pre pair (pre pair L))) (putK w.length zeroSide)) = _ at U
  rw [show 16+delay w=2+(6*w.length+(2+(4+(drainTime w.reverse+8)))) by omega,
    inputWord,preAppend,preAppend,zrunAdd,entry,Option.bind_some,zrunAdd,
    loadBankWord,Option.bind_some,zrunAdd,loadPair,Option.bind_some,zrunAdd,turn,
    Option.bind_some,zeroPad,zrunAdd,drainAtTwo _ _ _ rfl,Option.bind_some,
    List.length_reverse,U]
  unfold putK
  rw [addFront]

def carrierLeft (L : Side) := pre p (pre tag (pre pair (pre p L)))

theorem carrierGate (w : List Packet) (L : Side) :
    zrun (26+delay w) (a false (carrierLeft L) (pre (inputWord w) zeroSide)) =
      some (a false (pre p (pre pair (pre p L))) (pre p (pre marker (putK (w.length+1) zeroSide)))) := by
  rw [show 26+delay w=(16+delay w)+10 by omega,zrunAdd,bare,Option.bind_some,carrierLeft]
  unfold putK
  rw [addFront,makeMarked]

theorem carrierHalt (w : List Packet) (L : Side) :
    zrun (50+delay w) (a false (carrierLeft L) (pre (inputWord w) zeroSide)) =
      some (d1 (pre pair L) (pre p (pre marker (putK (w.length+2) zeroSide)))) := by
  rw [show 50+delay w=(26+delay w)+24 by omega,zrunAdd,carrierGate,Option.bind_some]
  have E := BB6.F368.PhaseNested.nestedMarkerHalt L (pop (putK (w.length+1) zeroSide))
  rw [splitAtZero _ (putZero (w.length+1))] at E
  rw [E]
  unfold putK
  rw [addFront k (w.length+1)]

theorem thinPairs (n : Nat) (L R : Side) :
    zrun (12*n) (a true (pre (powWord pair n) L) (pre p (pre p R))) =
      some (a true L (pre p (pre p (pre (powWord pair n) R)))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [show 12*(n+1)=12+12*n by omega,zrunAdd,addFront,thinPair,Option.bind_some,ih,
      show powWord pair (n+1)=powWord pair n++pair from rfl,preAppend]

def bankPackets (m : Nat) : List Packet := [.tagged,.tagged,.tagged]++List.replicate m .bank
private theorem bankLength (m : Nat) : (bankPackets m).length=m+3 := by
  simp [bankPackets,Nat.add_comm] <;> omega
private theorem bankDelay (m : Nat) : delay (bankPackets m)=48+14*m := by
  have E (n : Nat) : delay (List.replicate n Packet.bank)=14*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,delay,ih]; omega
  change 16+(16+(16+delay (List.replicate m Packet.bank)))=_
  rw [E]
  omega

private theorem bankWords (m : Nat) :
    bankWire (List.replicate m Packet.bank)=powWord block m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,show bankWire (Packet.bank::List.replicate m Packet.bank)=
      block++bankWire (List.replicate m Packet.bank) from rfl,ih,powAppend]

private theorem commuteBank (m : Nat) :
    pair++powWord block m=powWord block m++pair := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [powWord,←List.append_assoc pair,ih,List.append_assoc,List.append_assoc]
    rfl

theorem bankInput (m : Nat) : pre (inputWord (bankPackets m)) zeroSide =
      pre p (pre (powWord k 3) (pre pair (pre (powWord block m) zeroSide))) := by
  have H : bankWire (bankPackets m)=k++k++k++bankWire (List.replicate m Packet.bank) := by
      simp only [bankPackets,bankWire,List.flatMap_append,List.flatMap_cons,BB6.F368.PhaseParser.wire,
      List.flatMap_nil,List.nil_append,List.append_assoc]
  rw [inputWord,H,bankWords]
  simp only [List.append_assoc]
  rw [←commuteBank]
  simp only [preAppend]
  rfl

theorem bankHalt (m : Nat) (L : Side) :
    zrun (131+14*m)
      (a false (pre (powWord pair 7) (pre tag (pre tag (pre pair (pre p L)))))
        (pre p (pre p (pre (powWord block m) zeroSide)))) =
      some (d1 (pre pair L) (pre p (pre marker (putK (m+5) zeroSide)))) := by
  have C := carrierHalt (bankPackets m) L
  rw [bankDelay,bankLength,bankInput] at C
  rw [show 131+14*m=33+(50+(48+14*m)) by omega,zrunAdd,thinBank,Option.bind_some]
  exact C

def feederRight (m : Nat) : Side :=
  pre p (pre k (pre k (pre (powWord pair 5) (pre k (pre (powWord pair (1+3*m)) (pre k zeroSide))))))

def feederLeft (L : Side) := pre p (pre pair L)

theorem feederThin (m : Nat) (L : Side) :
    zrun (50+6*m) (a false (feederLeft L) (feederRight m)) =
      some (a true
        (pre (powWord pair (2+3*m)) (pre tag (pre (powWord pair 5) (pre tag (pre tag (pre pair (feederLeft L)))))))
        (pre p (pre p zeroSide))) := by
  rw [show 50+6*m=2+(6+(6+(2*5+(6+(2*(1+3*m)+(6+(4+8))))))) by omega,
    feederRight,zrunAdd,entry,Option.bind_some,zrunAdd,loadPacket,Option.bind_some,
    zrunAdd,loadPacket,Option.bind_some,zrunAdd,loadPairs,Option.bind_some,
    zrunAdd,loadPacket,Option.bind_some,zrunAdd,loadPairs,Option.bind_some,
    zrunAdd,loadPacket,Option.bind_some,zrunAdd,turn,Option.bind_some,thinEnter,
    zeroPad]
  rw [show 2+3*m=(1+3*m)+1 by omega]
  rw [addFront pair (1+3*m)]

private theorem powSum (w : List Bool) (a b : Nat) :
    powWord w (a+b)=powWord w a++powWord w b := by
  induction b with
  | zero => simp [powWord]
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega,powWord,ih,show powWord w (b+1)=powWord w b++w from rfl,
      List.append_assoc]

private theorem bankPow (m : Nat) : powWord block m=powWord pair (3*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show powWord block (m+1)=powWord block m++block from rfl,ih,
      show 3*(m+1)=3*m+3 by omega,powSum]
    rfl

theorem feederBank (m : Nat) (L : Side) :
    zrun (86+42*m) (a false (feederLeft L) (feederRight m)) =
      some (a false
        (pre (powWord pair 7) (pre tag (pre tag (pre pair (pre p (pre pair L))))))
        (pre p (pre p (pre (powWord block (m+1)) zeroSide)))) := by
  rw [show 86+42*m=(50+6*m)+(12*(2+3*m)+12) by omega,zrunAdd,feederThin,Option.bind_some,
    zrunAdd,thinPairs,Option.bind_some,thinTag]
  rw [bankPow,show 3*(m+1)=(2+3*m)+1 by omega]
  have E := addFront pair (2+3*m) zeroSide
  rw [E]
  rfl

theorem feederHalt (m : Nat) (L : Side) :
    zrun (231+56*m) (a false (feederLeft L) (feederRight m)) =
      some (d1 (pre pair (pre pair L)) (pre p (pre marker (putK (m+6) zeroSide)))) := by
  rw [show 231+56*m=(86+42*m)+(131+14*(m+1)) by omega,
    zrunAdd,feederBank,Option.bind_some,bankHalt]

#print axioms bankHalt
#print axioms feederBank
theorem feederCarrier (m : Nat) (L : Side) :
    zrun (119+42*m) (a false (feederLeft L) (feederRight m)) =
      some (a false (carrierLeft (pre pair L)) (pre (inputWord (bankPackets (m+1))) zeroSide)) := by
  rw [show 119+42*m=(86+42*m)+33 by omega,zrunAdd,feederBank,Option.bind_some,thinBank]
  rw [bankInput]
  rfl

theorem feederGate (m : Nat) (L : Side) :
    zrun (207+56*m) (a false (feederLeft L) (feederRight m)) =
      some (a false (pre p (pre pair (pre p (pre pair L)))) (pre p (pre marker (putK (m+5) zeroSide)))) := by
  rw [show 207+56*m=(119+42*m)+(26+delay (bankPackets (m+1))) by rw [bankDelay]; omega,
    zrunAdd,feederCarrier,Option.bind_some,carrierGate,bankLength]

#print axioms feederCarrier
#print axioms feederGate
#print axioms feederHalt
#print axioms thinEnter
#print axioms thinPair
#print axioms thinTag
#print axioms thinBank
#print axioms makeMarked
#print axioms carrierHalt
end BB6.F368.NestedOrigin
