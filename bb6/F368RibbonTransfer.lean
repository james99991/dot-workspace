import F368PumpedSeam

namespace BB6.F368.RibbonTransfer
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P enter fOnP bOnP)
open BB6.F368.AuthenticAllowed (powWord powAppend)
open BB6.F368.PumpedSeam (near qWord powConcat)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def A : List Bool := [false,true]
def Pword : List Bool := [true,false,true]
def S : List Bool := [true,false,false]
def endLeft : List Bool := [false,false,true,true]

def parentRight (j : Nat) : List Bool :=
  near ++ powWord A j ++ [true,true,false,true]

def parentLeft (n : Nat) : List Bool := powWord S n ++ endLeft

def childRight (n j : Nat) : List Bool :=
  near ++ powWord qWord n ++ powWord A (j+4)

private def inData (j : Nat) : List Bool :=
  List.replicate (j+2) false ++ [true,false]

private theorem zeroPad1 : push false zeroSide=zeroSide := by
  funext n
  cases n <;> rfl

private theorem rightWordsAppend (as bs : List Bool) :
    rightWords (as++bs)=rightWords as++rightWords bs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,rightWords,ih]

private theorem rightWordsZeros (n : Nat) :
    rightWords (List.replicate n false)=powWord [true,false] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [true,false]++rightWords (List.replicate n false)=_
    rw [ih,powAppend]

private theorem pairSwap (j : Nat) :
    [true]++powWord A j=powWord [true,false] j++[true] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [←powAppend A j,←powAppend [true,false] j]
    change [true,false]++([true]++powWord A j)=[true,false]++(powWord [true,false] j++[true])
    rw [ih]

private theorem parentPairs (j : Nat) :
    parentRight j=powWord [true,false] (j+2)++[true,true,true,false,true] := by
  have E : near++powWord A j=[true,false,true,false]++([true]++powWord A j) := rfl
  unfold parentRight
  rw [E,pairSwap,Nat.add_comm j 2,powConcat]
  simp only [List.append_assoc]
  rfl

private theorem rightWordsForm (j : Nat) :
    pre (rightWords (inData j++[false])) (push false zeroSide)=pre (parentRight j) zeroSide := by
  unfold inData
  rw [rightWordsAppend,rightWordsAppend,rightWordsZeros,parentPairs,preAppend,preAppend]
  change pre (powWord [true,false] (j+2))
      (pre [true,true,true,false,true] (push false (push false zeroSide)))=_
  rw [zeroPad1,zeroPad1,←preAppend]

private theorem bankPairsZeros (n : Nat) :
    (List.replicate n false).flatMap ReverseSweep.pair = powWord A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change A++(List.replicate n false).flatMap ReverseSweep.pair=_
    rw [ih,powAppend]

private theorem rightBankForm (j : Nat) :
    ReverseSweep.bank false (inData j)=[false,true,false,false]++powWord A (j+3) := by
  unfold ReverseSweep.bank inData
  rw [List.reverse_append,List.reverse_replicate,List.flatMap_append,bankPairsZeros]
  change ([false,true,false,false]++powWord A (j+2))++A=_
  rw [List.append_assoc]
  rfl

private theorem bootstrap (j : Nat) (L : Side) :
    zrun (2*j+17) (a false L (pre (parentRight j) zeroSide)) =
    some (d0 (push false (pre (powWord A (j+3)) L)) (P zeroSide)) := by
  have H := ReverseSweep.literalRightBank false false (inData j) L zeroSide
  rw [rightWordsForm,rightBankForm,zeroPad1,preAppend] at H
  have LEN : (inData j).length=j+4 := by simp [inData]
  rw [LEN] at H
  simp only [Bool.false_eq_true,ite_false] at H
  have J : 2*j+17=(2*(j+4+1)+4)+3 := by omega
  rw [J,zrunAdd,H,Option.bind_some]
  change zrun 3 (d0 (pre [false,true,false] (push false (pre (powWord A (j+3)) L))) zeroSide)=_
  exact left010 _ _

private theorem fundingOne (L R : Side) :
    zrun 12 (d0 (pre [false,false,true] L) (P R))=
    some (d0 (push false L) (P (pre A R))) := by
  change zrun (3+9) _=_
  rw [zrunAdd,fOnP,Option.bind_some,enter]
  rfl

private theorem fundingMany (n : Nat) (L R : Side) :
    zrun (12*n) (d0 (push false (pre (powWord A n) L)) (P R))=
    some (d0 (push false L) (P (pre (powWord A n) R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have J : 12*(n+1)=12+12*n := by omega
    rw [J,zrunAdd,←powAppend A n,preAppend]
    change ((zrun 12 (d0 (pre [false,false,true] (pre (powWord A n) L)) (P R))).bind _)=_
    rw [fundingOne,Option.bind_some,ih,←preAppend,powAppend]
    rfl

private theorem oldPayer (n : Nat) (L R : Side) :
    zrun (3*n) (d0 (push false (pre (powWord S n) L)) (P R))=
    some (d0 (push false L) (P (pre (powWord Pword n) R))) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have J : 3*(n+1)=3+3*n := by omega
    rw [J,zrunAdd,←powAppend S n,preAppend]
    change ((zrun 3 (d0 (pre [false,true,false] (push false (pre (powWord S n) L))) (P R))).bind _)=_
    rw [left010,Option.bind_some]
    change zrun (3*n) (d0 (push false (pre (powWord S n) L)) (P (pre Pword R)))=_
    rw [ih,←preAppend]
    rfl

private theorem lastB (L R : Side) :
    zrun 22 (d0 (push false (pre endLeft L)) (P R))=
    some (a false (push true L) (pre near (pre A R))) := rfl

private theorem movedPair (n : Nat) :
    A++powWord Pword n=powWord qWord n++A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←powAppend Pword n,←powAppend qWord n]
    have K : A++Pword=qWord++A := rfl
    calc A++(Pword++powWord Pword n)
        = (A++Pword)++powWord Pword n := (List.append_assoc ..).symm
      _ = qWord++(A++powWord Pword n) := by rw [K,List.append_assoc]
      _ = (qWord++powWord qWord n)++A := by rw [ih,List.append_assoc]

/-- Every prepared parent of the indicated form emits exactly
the Q ribbon with the same arbitrary old suffix. The clock
counts primitive defined moves, independent of that suffix. -/
theorem literalPredecessor (n j : Nat) (L : Side) :
    zrun (14*j+75+3*n)
      (a false (pre (parentLeft n) L) (pre (parentRight j) zeroSide))=
    some (a false (push true L) (pre (childRight n j) zeroSide)) := by
  have split : 14*j+75+3*n=(2*j+17)+12*(j+3)+3*n+22 := by omega
  rw [split,zrunAdd,zrunAdd,zrunAdd,bootstrap,Option.bind_some,fundingMany,Option.bind_some]
  rw [parentLeft,preAppend,oldPayer,Option.bind_some,lastB]
  rw [childRight,preAppend,preAppend]
  rw [←preAppend A (powWord Pword n),movedPair,preAppend (powWord qWord n) A]
  rw [←preAppend A (powWord A (j+3)),powAppend]

#print axioms literalPredecessor
open BB6.F368.BufferedWire (encode bits bit)
open BB6.F368.CodeWords (Canonical finiteCanon preFinite)
open BB6.F368.FiniteProduct (DFA)
open BB6.F368.FatalProductCertificate (allowed)
open BB6.F368.AuthenticAllowed (accepted Anchor powMap powReverse)
open BB6.F368.RightLanguage (Lang)

private theorem parentWire (n j : Nat) (ls : List Bool) :
    encode false (parentLeft n++ls) (parentRight j)=
    [1,0,1,1]++powWord [1,0] j++[1,0,1,0,1,2,0]++
    powWord [1,0,0] n++[0,0,1,1]++bits ls := by
  unfold encode parentLeft parentRight bits
  rw [List.reverse_append,List.reverse_append,powReverse]
  simp only [List.map_append,powMap,List.append_assoc]
  rfl

private theorem readAppend (d : DFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem rightLoop (j : Nat) :
    allowed.read 6 (powWord [1,0] (j+1))∈[15,27,31] := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [powWord,readAppend]
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ih
    rcases ih with H|H|H <;> rw [H] <;> decide

private theorem headLoop (q : Nat) (h : q∈[15,27,31]) :
    allowed.read q [1,0,1,0,1,2,0]=44 := by
  simp at h
  rcases h with rfl|rfl|rfl <;> rfl

private theorem leftLoop (n : Nat) : allowed.read 44 (powWord [1,0,0] n)∈[44,48] := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [powWord,readAppend]
    simp at ih
    rcases ih with H|H <;> rw [H] <;> decide

private theorem marker (q : Nat) (h : q∈[44,48]) : allowed.read q [0,0,1,1]=44 := by
  simp at h
  rcases h with rfl|rfl <;> rfl

private theorem suffixClosed (ls : List Bool) (q : Nat) (H : q∈[44,48]) :
    allowed.read q (bits ls)∈[44,48] := by
  induction ls generalizing q with
  | nil => exact H
  | cons b ls ih =>
    change allowed.read (allowed.next q (bit b)) (bits ls)∈[44,48]
    apply ih
    simp at H
    rcases H with rfl|rfl <;> cases b <;> decide

private theorem suffixAccept (ls : List Bool) (H : Canonical ls) :
    allowed.accept (allowed.read 44 (bits ls))=true := by
  rcases H with rfl|⟨t,rfl⟩
  · rfl
  · change allowed.accept (allowed.read 44 (bits (t++[true])))=true
    rw [show bits (t++[true])=bits t++[1] by simp [bits,bit],readAppend]
    have K := suffixClosed t 44 (by decide)
    simp at K
    rcases K with G|G <;> rw [G] <;> rfl

/-- All surviving rows have a prepared predecessor in the
current 68-state allowed language, not just a possible predecessor
under the unguarded scanner. -/
theorem parentAccepted (n j : Nat) (ls : List Bool) (H : Canonical ls)
    (guard : n=1 ∨ 0<j) : accepted false (parentLeft n++ls) (parentRight j) := by
  unfold accepted
  rw [parentWire,readAppend,readAppend,readAppend,readAppend,readAppend]
  cases j with
  | zero =>
    have N : n=1 := guard.resolve_right (by decide)
    subst n
    exact suffixAccept _ H
  | succ j =>
    have E := headLoop _ (rightLoop j)
    change allowed.accept (allowed.read (allowed.read (allowed.read
      (allowed.read (allowed.read 6 (powWord [1,0] (j+1))) [1,0,1,0,1,2,0])
      (powWord [1,0,0] n)) [0,0,1,1]) (bits ls))=true
    rw [E,marker _ (leftLoop n)]
    exact suffixAccept _ H

private theorem langAppend (q : BB6.F368.RightLanguage.S) (as bs : List Bool) :
    BB6.F368.RightLanguage.run q (as++bs)=
      BB6.F368.RightLanguage.run (BB6.F368.RightLanguage.run q as) bs := List.foldl_append

private theorem langLoop (j : Nat) :
    BB6.F368.RightLanguage.run .s4 (powWord A j)=.s4 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [powWord,langAppend,ih]; rfl

theorem preparedAnchor (n j : Nat) (L : Side) (H : FiniteSide L)
    (guard : n=1 ∨ 0<j) :
    Anchor (a false (pre (parentLeft n) L) (pre (parentRight j) zeroSide)) := by
  obtain ⟨ls,C,rfl⟩ := finiteCanon L H
  refine ⟨false,parentLeft n++ls,parentRight j,?_,parentAccepted n j ls C guard,?_,?_⟩
  · rw [preAppend]
  · exact ⟨pre ([false,true]++powWord A j++[true,true,false,true]) zeroSide,rfl⟩
  · refine ⟨parentRight j,rfl,?_⟩
    rw [parentRight,langAppend,langAppend]
    change BB6.F368.RightLanguage.Good
      (BB6.F368.RightLanguage.run (BB6.F368.RightLanguage.run .s4 (powWord A j)) [true,true,false,true])
    rw [langLoop]; exact Or.inr rfl

/-- This counterexample rules out replacing the three strips by
the opaque nine-bit halt guard: an allowed prepared predecessor
enters that broader guard at 78 steps and then stops. -/
theorem preparedTwoEpisodeStop :
    Anchor (a false (pre (parentLeft 1) zeroSide) (pre (parentRight 0) zeroSide)) ∧
    zrun 78 (a false (pre (parentLeft 1) zeroSide) (pre (parentRight 0) zeroSide))=
      some (a false (push true zeroSide) (pre (childRight 1 0) zeroSide)) ∧
    zrun 99 (a false (pre (parentLeft 1) zeroSide) (pre (parentRight 0) zeroSide))=
      some (d1 zeroSide (pre [true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false,true] zeroSide)) := by
  refine ⟨preparedAnchor 1 0 zeroSide (preFinite []) (Or.inl rfl),literalPredecessor 1 0 _,?_⟩
  rw [show (99:Nat)=78+21 by decide,zrunAdd,literalPredecessor 1 0 zeroSide,Option.bind_some]
  rfl

#print axioms preparedAnchor
#print axioms preparedTwoEpisodeStop
end BB6.F368.RibbonTransfer
