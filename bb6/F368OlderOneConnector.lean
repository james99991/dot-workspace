import F368BirthRepair
import F368CleanBP

/- A different ancestor of the N=1,m=0 separator family. The
older left 1 surviving at the output is inherited, not deposited.
Both this source and the empty-left connector can produce a
separated case; they must not be conflated. -/
namespace BB6.F368.OlderOneConnector
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q thin)
open BB6.F368.TailPhase (alternatingAdd qpPower)
open BB6.F368.CleanBP (pairBits bankAsPairs)
open BB6.F368.BirthRepair (separatedAlternating rightRunWithLast)

set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

def oldStem : List Bool :=
  [true,false,false,false,true,false,false,false,true,false,false,false,true]
def source (n : Nat) : Side := P (alternating n (Q (P zeroSide)))

private def prep (n : Nat) : List Bool := false::(List.replicate n false++[false,true,false])

private theorem zeroPad : push false zeroSide=zeroSide := by
  funext i; cases i <;> rfl

private theorem sweepTail (n : Nat) :
    push true (alternating n (Q (P zeroSide))) =
    pre (rightWords (List.replicate n false++[false,true,false,false])) (push false zeroSide) := by
  induction n with
  | zero =>
    change pre [true,false,true,true,true,false,true] zeroSide =
      pre [true,false,true,true,true,false,true] (push false (push false zeroSide))
    rw [zeroPad,zeroPad]
  | succ n ih =>
    change pre [true,false] (push true (alternating n (Q (P zeroSide)))) =
      pre [true,false] (pre (rightWords (List.replicate n false++[false,true,false,false])) (push false zeroSide))
    rw [ih]

private theorem sourceForm (n : Nat) :
    source n = pre (rightWords (prep n++[false])) (push false zeroSide) := by
  unfold source prep
  change pre [true,false] (push true (alternating n (Q (P zeroSide)))) =
    pre [true,false] (pre (rightWords (List.replicate n false++[false,true,false]++[false])) (push false zeroSide))
  rw [sweepTail,List.append_assoc]
  rfl

private theorem onesPairs (n : Nat) (L : Side) :
    pre (pairBits (List.replicate n true)) L=alternating n L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pre ([false,true]++pairBits (List.replicate n true)) L=_
    rw [preAppend,ih]; rfl

private theorem bankShape (n : Nat) (L : Side) :
    pre (ReverseSweep.bank false (prep n)) L =
      pre [false,true,false,false,false,true] (alternating (n+2) L) := by
  rw [bankAsPairs]
  have E : (prep n).reverse.map not++[!false] =
      [true,false,true]++List.replicate (n+2) true := by
    unfold prep
    simp only [List.reverse_cons,List.reverse_append,List.reverse_replicate,List.map_append,List.map_replicate]
    change ([true,false,true]++List.replicate n true++[true])++[true] = _
    rw [List.replicate_succ',List.replicate_succ']
    simp only [List.append_assoc]
  rw [E,show pairBits ([true,false,true]++List.replicate (n+2) true)=
      [false,true,false,false,false,true]++pairBits (List.replicate (n+2) true) from List.flatMap_append,
    preAppend,onesPairs]

private theorem startCore (L : Side) :
    zrun 6 (d0 (pre [false,true,false,false,false,true] L) zeroSide)=
      some (a true L (P (P zeroSide))) := rfl

private theorem firstReturn (n : Nat) (L : Side) :
    zrun (2*n+20) (a false L (source n))=
      some (a true (alternating (n+2) L) (P (P zeroSide))) := by
  have B := ReverseSweep.literalRightBank false false (prep n) L zeroSide
  rw [←sourceForm,bankShape] at B
  have Z : 2*((prep n).length+1)+(if false then 2 else 4)=2*n+14 := by
    simp [prep]; omega
  rw [Z] at B
  have E : push false (pre (rightWords (prep n++[false])) (push false zeroSide)) =
       push false (pre (rightWords (prep n++[false])) (push false zeroSide)) := rfl
  -- Remove only the untouched delimiter zero on the output tape.
  change zrun (2*n+14) (a false L (source n)) =
      some (d0 (pre [false,true,false,false,false,true] (alternating (n+2) L)) (push false zeroSide)) at B
  rw [show 2*n+20=(2*n+14)+6 by omega,zrunAdd,B,Option.bind_some,zeroPad,startCore]

private theorem spendPairs (n : Nat) (L : Side) :
    zrun (12*(n+2)) (a true (alternating (n+2) L) (P (P zeroSide))) =
      some (a true L (pre [true,false,true,true] (alternating (n+3) zeroSide))) := by
  have H := alternatingReturns (n+2) L (push true zeroSide)
  change zrun (12*(n+2)) (a true (alternating (n+2) L) (P (P zeroSide))) =
      some (a true L (pre [true,false,true,true] (alternating (n+2) (alternating 1 zeroSide)))) at H
  rw [←alternatingAdd] at H
  exact H

private theorem last44 (L R : Side) :
    zrun 44 (a true (pre oldStem L) (thin R)) =
       some (a false (push true L) (rightRunWithLast 1 2 true (push true (push false R)))) := rfl

theorem inheritedOneTransfer (n : Nat) (L : Side) :
    zrun (14*n+88) (a false (pre oldStem L) (source n)) =
       some (a false (push true L) (separatedAlternating 1 0 (n+3))) := by
  rw [show 14*n+88=(2*n+20)+(12*(n+2)+44) by omega,zrunAdd,firstReturn,Option.bind_some,
    zrunAdd,spendPairs,Option.bind_some]
  change zrun 44 (a true (pre oldStem L) (thin (push true (alternating (n+2) zeroSide)))) = _
  rw [last44]
  rfl

#print axioms inheritedOneTransfer
end BB6.F368.OlderOneConnector
