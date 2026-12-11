import F368DigitGrammar

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace BB6.F368.SeparatorReset
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q thin pairPre)
open BB6.F368.RightLanguage (blockBits blockData firstPAdaptor Lang)
open BB6.F368.TailPhase (aw hDigits awBits qpPower blockBank tokenEofErase tokenSepErase)
open BB6.F368.WideGate (pairDigits pairPreAppend)
open BB6.F368.HomogeneousSeam (iter iterComm leftBlock advance wideClock exactRight blockLength blockComm
  thinDoubleIter evenBlocks)
open BB6.F368.DigitGrammar (grammarEarly word clock output)

def lastTwo (L : Side) := pre [false,true,false,true] L

theorem bankBlocksAny (n : Nat) (L : Side) :
    pairPre (hDigits (aw n)++[true,true]) L =
      iter leftBlock n (lastTwo L) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pairPre (hDigits ([false,true]++aw n)++[true,true]) L = _
    rw [BB6.F368.TailPhase.hAppend,blockComm,List.append_assoc,pairPreAppend,ih]
    exact iterComm leftBlock n (lastTwo L)

theorem separatorBoot (n : Nat) (L R : Side) :
    zrun (6*(n+1)+12) (a false L (P (qpPower (n+1) (P R)))) =
      some (a true (iter leftBlock n (lastTwo L)) (thin (P R))) := by
  have B := awBits (n+1) [] (P R)
  rw [List.append_nil] at B
  change pre (blockBits (aw (n+1))) (P R)=qpPower (n+1) (P R) at B
  rw [←B,firstPAdaptor]
  have C : 6*(n+1)+12=2*((false::blockData (aw (n+1))).length+1)+2+6 := by
    simp [blockLength]; omega
  rw [C,zrunAdd]
  have H := exactRight false true (false::blockData (aw (n+1))) L (push true R)
  simp only [List.cons_append] at H
  change zrun (2*((false::blockData (aw (n+1))).length+1)+2)
    (a false L (pre (rightWords (false::(blockData (aw (n+1))++[true]))) (pre [false,true] R))) = _ at H
  rw [H,Option.bind_some,blockBank,bankBlocksAny,iter,←iterComm]
  rfl

def oddOutput (R : Side) : Side :=
  pre [true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,false] R
def evenOutput (R : Side) : Side :=
  pre [true,false,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false] R

theorem emptyOddEnd (R : Side) :
    zrun 55 (a true (lastTwo zeroSide) (thin R)) =
       some (a false zeroSide (oddOutput R)) := rfl

theorem emptyEvenEnd (R : Side) :
    zrun 51 (a true (leftBlock (lastTwo zeroSide)) (thin R)) =
       some (a false zeroSide (evenOutput R)) := rfl

/-- Entire wide-to-wide transfer through an arbitrary positive number
of homogeneous QP chunks, when the old left is empty and the next
right token is a separator. The farther right never affects the clock
or the restored empty left. -/
theorem separatorOddEmpty (m : Nat) (R : Side) :
    zrun (56*m+73) (a false zeroSide (P (qpPower (2*m+1) (P R)))) =
      some (a false zeroSide (oddOutput (iter advance m (P R)))) := by
  rw [show 56*m+73=(6*(2*m+1)+12)+(44*m+55) by omega,zrunAdd,
    separatorBoot,Option.bind_some,evenBlocks,zrunAdd,thinDoubleIter,Option.bind_some,emptyOddEnd]

theorem separatorEvenEmpty (m : Nat) (R : Side) :
    zrun (56*m+75) (a false zeroSide (P (qpPower (2*m+2) (P R)))) =
      some (a false zeroSide (evenOutput (iter advance m (P R)))) := by
  rw [show 56*m+75=(6*((2*m+1)+1)+12)+(44*m+51) by omega,zrunAdd,
    separatorBoot,Option.bind_some,iter,evenBlocks,zrunAdd,thinDoubleIter,Option.bind_some,emptyEvenEnd]

def stampWord (R : Side) := pre (blockBits [false,false,true,false,false]) R

theorem stripAdvance (m : Nat) (R : Side) :
    push false (iter advance m (P R)) =
       iter stampWord m (alternating 2 R) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iter,iter,←iterComm,←iterComm,BB6.F368.HomogeneousSeam.stampTokens,ih]
    rfl

theorem oddRightTokens (m : Nat) (R : Side) :
    oddOutput (iter advance m (P R)) =
       P (qpPower 1 (alternating 3 (iter stampWord m (alternating 2 R)))) := by
  have E (T : Side) : oddOutput T=P (qpPower 1 (alternating 3 (push false T))) := rfl
  rw [E,stripAdvance]

theorem evenRightTokens (m : Nat) (R : Side) :
    evenOutput (iter advance m (P R)) =
       P (qpPower 2 (alternating 2 (iter stampWord m (alternating 2 R)))) := by
  have E (T : Side) : evenOutput T=P (qpPower 2 (alternating 2 (push false T))) := rfl
  rw [E,stripAdvance]

/-- The measured source of the exceptional wide-born inherited seam.
Consume exactly P K A A P without inspecting its farther tail. -/
theorem separatorMixedBirth (R : Side) :
    zrun 27 (a false zeroSide
      (pre [true,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true] R)) =
      some (a false (pre [true,false,true,false,true] zeroSide)
        (pre [true,false,true,false,true,true,true,false,true,false,true] R)) := rfl

/-- When the first inherited token after the separator was W=1101,
the output joins it to A, producing an additional whole K group.
The remaining inherited token word still needs a phase test. -/
theorem separatorMixedBirthW (R : Side) :
    zrun 27 (a false zeroSide
      (pre [true,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,
            true,true,false,true] R)) =
      some (a false (pre [true,false,true,false,true] zeroSide) (P (qpPower 2 R))) := rfl

theorem seamEvenRightTokens (m : Nat) (L R : Side) :
    zrun (56*m+75) (a false (push true L) (P (qpPower (2*m+2) (P R)))) =
      some (a false L (P (alternating 1 (qpPower 1
        (alternating 2 (iter stampWord m (alternating 2 R))))))) := by
  have E (T : Side) :
      pre [true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false] T =
      P (alternating 1 (qpPower 1 (alternating 2 (push false T)))) := rfl
  have H := BB6.F368.HomogeneousSeam.homogeneousEven true m L R
  change zrun (BB6.F368.HomogeneousSeam.wideClock true (2*m+2) + (44*m+51))
      (a false (push true L) (P (qpPower (2*m+2) (P R)))) =
    some (a false L (pre [true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,false]
      (iter advance m (P R)))) at H
  rw [E,stripAdvance] at H
  have C : BB6.F368.HomogeneousSeam.wideClock true (2*m+2)+(44*m+51)=56*m+75 := by
    unfold BB6.F368.HomogeneousSeam.wideClock
    simp; omega
  rwa [C] at H

def end101010 : Side := pre [true,false,true,false,true,false] zeroSide
def shortSeam : Side := pre [true,false,true,false,true] zeroSide

/-- Eliminate an entire three-return chain for the unusual separator.
The arbitrary inherited suffix is never read. -/
theorem separatorCycleCore (S : Side) :
    zrun 57 (d0 end101010 (Q (P S))) =
      some (a false shortSeam (P (qpPower 2 S))) := rfl

theorem separatorCycle (b : Bool) (gs : List Bool) (R : Side) :
    zrun (BB6.F368.TailPhase.groupTime b gs+57)
      (a false (pre [false,b] (bank gs end101010)) (thin R)) =
       some (a false shortSeam (P (qpPower (gs.length+2) (push false R)))) := by
  rw [zrunAdd,BB6.F368.TailPhase.thinZeroGroup,Option.bind_some]
  exact separatorCycleCore (qpPower gs.length (push false R))

/-- The suffix test needed after the unusual separator is exactly the
same observer on the original inherited token word, independent of how
many groups the grouped thin entrance consumed. -/
theorem separatorCycleEof (b : Bool) (gs : List Bool) (R : Side) (ts : List Bool)
    (same : push false R = pre (blockBits ts) zeroSide)
    (h : BB6.F368.TailPhase.safe (BB6.F368.TailPhase.hTag ts))
    (valid : Lang (P (qpPower (gs.length+2) (push false R)))) :
    ∃ k c, zrun ((BB6.F368.TailPhase.groupTime b gs+57)+k)
      (a false (pre [false,b] (bank gs end101010)) (thin R))=some c ∧
       BB6.F368.ThinGate.Leaves c ∧ ¬ BB6.F368.LeftProvenance.Has11 c.l := by
  have E := awBits (gs.length+2) ts zeroSide
  rw [same,←E] at valid
  obtain ⟨k,c,rs,lv,hs⟩ := tokenEofErase (gs.length+2) ts [true,true] h valid
  rw [E,←same] at rs
  refine ⟨k,c,?_,lv,hs⟩
  rw [zrunAdd,separatorCycle,Option.bind_some]
  exact rs

theorem separatorMixedEof (ts : List Bool)
    (h : BB6.F368.TailPhase.safe (hDigits ts |>.foldl BB6.F368.ThinGate.pairStep (.start .qp)))
    (valid : Lang (P (qpPower 2 (pre (blockBits ts) zeroSide)))) :
    ∃ k c, zrun (27+k) (a false zeroSide
      (pre [true,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,
            true,true,false,true] (pre (blockBits ts) zeroSide)))=some c ∧
       BB6.F368.ThinGate.Leaves c ∧ ¬ BB6.F368.LeftProvenance.Has11 c.l := by
  have U := awBits 2 ts zeroSide
  rw [←U] at valid
  obtain ⟨k,c,rs,lv,hs⟩ := tokenEofErase 2 ts [true,true] h valid
  rw [U] at rs
  refine ⟨k,c,?_,lv,hs⟩
  rw [zrunAdd,separatorMixedBirthW,Option.bind_some]
  exact rs

#print axioms seamEvenRightTokens
#print axioms separatorCycleCore
#print axioms separatorCycle
#print axioms separatorCycleEof
#print axioms oddRightTokens
#print axioms evenRightTokens
#print axioms separatorMixedEof
#print axioms separatorOddEmpty
#print axioms separatorEvenEmpty
#print axioms separatorMixedBirth
#print axioms separatorMixedBirthW
end BB6.F368.SeparatorReset
