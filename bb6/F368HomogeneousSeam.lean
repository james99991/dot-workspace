import F368TailPhase

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace BB6.F368.HomogeneousSeam
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q thin pairPre)
open BB6.F368.WideGate (pairDigits pairPreAppend)
open BB6.F368.RightLanguage (blockBits blockData firstPAdaptor noPAdaptor)
open BB6.F368.TailPhase (aw hDigits awBits qpPower blockBank)

def leftBlock (L : Side) : Side := pre [false,true,false,false,false,true] L
def leftEnd (L : Side) : Side := pre [false,true,false,true,true] L
def advance (R : Side) : Side :=
  pre [true,false,true,true,true,false,true,false,true,false,true,false] R

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | k+1, a => iter f k (f a)

theorem iterComm {α : Type} (f : α → α) (k : Nat) (a : α) :
    f (iter f k a) = iter f k (f a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih (f a)

/-- Exact positive-time block with arbitrary unread tails on both sides. -/
theorem thinDouble (L R : Side) :
    zrun 44 (a true (leftBlock (leftBlock L)) (thin R)) =
      some (a true L (thin (advance R))) := rfl

theorem thinDoubleIter (k : Nat) (L R : Side) :
    zrun (44*k) (a true (iter (fun s => leftBlock (leftBlock s)) k L) (thin R)) =
      some (a true L (thin (iter advance k R))) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,zrunAdd,iter,←iterComm]
    rw [thinDouble,Option.bind_some,ih]
    rfl

theorem thinEvenEnd (L R : Side) :
    zrun 51 (a true (leftBlock (leftEnd L)) (thin R)) =
      some (a false L (pre [true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false] R)) := rfl

theorem thinOddEnd (L R : Side) :
    zrun 36 (a true (leftEnd (push false L)) (thin R)) =
      some (d0 L (pre [true,false,true,true,false,true,false,true,false,true,false] R)) := rfl

theorem exactRight (x b : Bool) (vs : List Bool) (L R : Side) :
    zrun (2*(vs.length+1)+(if b then 2 else 4))
      (a x L (pre (rightWords (vs++[b])) (push false R))) =
      some (d0 (pairPre (pairDigits x (vs++[b])) L) (push false R)) := by
  induction vs generalizing x L with
  | nil => cases x <;> cases b <;> rfl
  | cons v vs ih =>
    have H : 2*((v::vs).length+1)+(if b then 2 else 4) =
      2+(2*(vs.length+1)+(if b then 2 else 4)) := by simp; omega
    rw [H,zrunAdd]
    change (zrun 2 (a x L (pre [true,v] (pre (rightWords (vs++[b])) (push false R))))).bind _ = _
    rw [rightPair,Option.bind_some,ih]
    change some (d0 (pairPre (pairDigits v (vs++[b])) (pre [false,!x] L)) _) =
      some (d0 (pairPre (pairDigits v (vs++[b])++[!x]) L) _)
    rw [pairPreAppend]
    rfl

theorem blockLength (n : Nat) : (blockData (aw n)).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (blockData ([false,true]++aw n)).length = _
    unfold blockData at *
    rw [List.flatMap_append,List.length_append,ih]
    simp [BB6.F368.RightLanguage.evenData]
    omega

theorem blockComm (n : Nat) :
    hDigits (aw n) ++ hDigits [false,true] = hDigits [false,true] ++ hDigits (aw n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change hDigits ([false,true]++aw n) ++ hDigits [false,true] =
      hDigits [false,true] ++ hDigits ([false,true]++aw n)
    rw [BB6.F368.TailPhase.hAppend, ←List.append_assoc, ih, List.append_assoc, ih]

theorem bankBlocks (n : Nat) (L : Side) :
    pairPre (hDigits (aw n)++[true,true]) (push true L) =
      iter leftBlock n (leftEnd L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pairPre (hDigits ([false,true]++aw n)++[true,true]) (push true L) = _
    rw [BB6.F368.TailPhase.hAppend,blockComm,List.append_assoc,pairPreAppend,ih]
    exact iterComm leftBlock n (leftEnd L)

def wideClock (b : Bool) (n : Nat) := 6*n + (if b then 12 else 14)

theorem wideBootCore (b : Bool) (n : Nat) (L R : Side) :
    zrun (wideClock b (n+1))
      (a false (push true L)
        (pre (rightWords ((false::blockData (aw (n+1)))++[b])) (push false R))) =
      some (a true (iter leftBlock n (leftEnd L)) (thin (pre [true,false] R))) := by
  have E : wideClock b (n+1) =
      (2*((false::blockData (aw (n+1))).length+1)+(if b then 2 else 4))+6 := by
    simp only [wideClock,List.length_cons,blockLength]
    cases b <;> simp <;> omega
  rw [E,zrunAdd,exactRight,Option.bind_some]
  change zrun 6 (d0 (pairPre (pairDigits false (false::(blockData (aw (n+1))++[b]))) (push true L)) _) = _
  rw [blockBank,bankBlocks,iter,←iterComm]
  rfl

private theorem delimiterZero : push false zeroSide=zeroSide := by
  funext n; cases n <;> rfl

theorem wideBootEOF (n : Nat) (L : Side) :
    zrun (wideClock false (n+1)) (a false (push true L) (P (qpPower (n+1) zeroSide))) =
      some (a true (iter leftBlock n (leftEnd L)) (thin (pre [true,false] zeroSide))) := by
  have H := awBits (n+1) [] zeroSide
  rw [List.append_nil] at H
  change pre (blockBits (aw (n+1))) zeroSide=qpPower (n+1) zeroSide at H
  rw [← H, noPAdaptor]
  simpa only [delimiterZero,List.cons_append] using wideBootCore false n L zeroSide

theorem wideBootSeparator (n : Nat) (L R : Side) :
    zrun (wideClock true (n+1)) (a false (push true L) (P (qpPower (n+1) (P R)))) =
      some (a true (iter leftBlock n (leftEnd L)) (thin (pre [true,false,true] R))) := by
  have H := awBits (n+1) [] (P R)
  rw [List.append_nil] at H
  change pre (blockBits (aw (n+1))) (P R)=qpPower (n+1) (P R) at H
  rw [← H, firstPAdaptor]
  exact wideBootCore true n L (push true R)

theorem evenBlocks (k : Nat) (L : Side) :
    iter leftBlock (2*k) L = iter (fun s => leftBlock (leftBlock s)) k L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=(2*k+1)+1 by omega,iter,iter,iter,ih]

theorem evenTransferCore (k : Nat) (L R : Side) :
    zrun (44*k+51) (a true (iter leftBlock (2*k+1) (leftEnd L)) (thin R)) =
      some (a false L (pre [true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false]
        (iter advance k R))) := by
  rw [iter,evenBlocks,zrunAdd,thinDoubleIter,Option.bind_some,thinEvenEnd]

theorem oddTransferCore (k : Nat) (L R : Side) :
    zrun (44*k+36) (a true (iter leftBlock (2*k) (leftEnd (push false L))) (thin R)) =
      some (d0 L (pre [true,false,true,true,false,true,false,true,false,true,false]
        (iter advance k R))) := by
  rw [evenBlocks,zrunAdd,thinDoubleIter,Option.bind_some,thinOddEnd]

def homRight (sep : Bool) (n : Nat) (R : Side) : Side :=
  P (qpPower n (if sep then P R else zeroSide))
def thinTail (sep : Bool) (R : Side) : Side :=
  if sep then pre [true,false,true] R else pre [true,false] zeroSide

theorem homogeneousEven (sep : Bool) (k : Nat) (L R : Side) :
    zrun (wideClock sep (2*k+2)+(44*k+51))
      (a false (push true L) (homRight sep (2*k+2) R)) =
        some (a false L (pre [true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false]
          (iter advance k (thinTail sep R)))) := by
  rw [zrunAdd]
  cases sep with
  | false =>
    change (zrun (wideClock false ((2*k+1)+1))
      (a false (push true L) (P (qpPower ((2*k+1)+1) zeroSide)))).bind _=_
    rw [wideBootEOF,Option.bind_some,evenTransferCore]
    rfl
  | true =>
    change (zrun (wideClock true ((2*k+1)+1))
      (a false (push true L) (P (qpPower ((2*k+1)+1) (P R))))).bind _=_
    rw [wideBootSeparator,Option.bind_some,evenTransferCore]
    rfl

theorem homogeneousOdd (sep : Bool) (k : Nat) (L R : Side) :
    zrun (wideClock sep (2*k+1)+(44*k+36))
      (a false (pre [true,false] L) (homRight sep (2*k+1) R)) =
        some (d0 L (pre [true,false,true,true,false,true,false,true,false,true,false]
          (iter advance k (thinTail sep R)))) := by
  rw [zrunAdd]
  cases sep with
  | false =>
    change (zrun (wideClock false (2*k+1))
      (a false (push true (push false L)) (P (qpPower (2*k+1) zeroSide)))).bind _=_
    rw [wideBootEOF,Option.bind_some,oddTransferCore]
    rfl
  | true =>
    change (zrun (wideClock true (2*k+1))
      (a false (push true (push false L)) (P (qpPower (2*k+1) (P R))))).bind _=_
    rw [wideBootSeparator,Option.bind_some,oddTransferCore]
    rfl

theorem oddShortEnd (R : Side) :
    zrun 8 (d0 (pre [true,false,true] zeroSide) R) = some (a false zeroSide (P (Q R))) := by
  rfl

theorem homogeneousOddShort (sep : Bool) (k : Nat) (R : Side) :
    zrun ((wideClock sep (2*k+1)+(44*k+36))+8)
      (a false (pre [true,false,true,false,true] zeroSide) (homRight sep (2*k+1) R)) =
        some (a false zeroSide (P (Q (pre [true,false,true,true,false,true,false,true,false,true,false]
          (iter advance k (thinTail sep R)))))) := by
  change zrun _ (a false (pre [true,false] (pre [true,false,true] zeroSide)) _)=_
  rw [zrunAdd,homogeneousOdd,Option.bind_some,oddShortEnd]

/-- The suffix stamp is A A W A A in the right token language.
It can send a good tag to escape, so a good tag at the beginning
of the homogeneous block is not itself a conserved invariant. -/
theorem stampTokens (R : Side) :
    push false (advance R) = pre (blockBits [false,false,true,false,false]) (push false R) := rfl

def stampTag (s : BB6.F368.ThinGate.Scan) : BB6.F368.ThinGate.Scan :=
  hDigits [false,false,true,false,false] |>.foldl BB6.F368.ThinGate.pairStep s

theorem stampTagRows :
    stampTag (.start .qp) = .exit ∧ stampTag .zo = .zero .p ∧
    stampTag (.zero .p) = .zo ∧ stampTag (.zz .qp) = .exit ∧
    stampTag (.one .p) = .one .p ∧ stampTag .exit = .exit := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms stampTokens
#print axioms stampTagRows
#print axioms homogeneousEven
#print axioms homogeneousOdd
#print axioms homogeneousOddShort
#print axioms wideBootEOF
#print axioms wideBootSeparator
#print axioms evenTransferCore
#print axioms oddTransferCore
end BB6.F368.HomogeneousSeam
