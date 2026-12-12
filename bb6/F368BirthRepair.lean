import F368SeparatorResidue
import F368CleanSeam

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace BB6.F368.BirthRepair
open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q thin fOnP enter pairPre)
open BB6.F368.WideGate (pairDigits pairPreAppend)
open BB6.F368.TailPhase (qpPower pairDigitsLast alternatingAdd)
open BB6.F368.SeparatorResidue (ones run101 peelTriples powAppend onesAdd)
open BB6.F368.LeftProvenance (Has11 AdjAt preIndex)

def rightRun (n k : Nat) (T : Side) : Side :=
  P (qpPower n (alternating k (push false (push false T))))

def sourceDigits (n : Nat) : List Bool :=
  List.flatten (List.replicate n [false,true,false])

def residueLeft (n : Nat) (L : Side) : Side :=
  push true (pairPre (run101 n++[true,true]) L)

private theorem pushFalseZero : push false zeroSide=zeroSide := by
  funext i
  cases i <;> rfl

private theorem rightWordsAppend (u v : List Bool) :
    rightWords (u++v)=rightWords u++rightWords v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [rightWords,ih]

private theorem sourceDigitsAppend (n : Nat) :
    sourceDigits (n+1)=[false,true,false]++sourceDigits n := by
  simp [sourceDigits,List.replicate_succ,List.flatten_cons]

private theorem prefixAlternatingDigits (k : Nat) (T : Side) :
    push true (alternating k (push false (push false T)))=
      pre (rightWords (List.replicate (k+1) false)) (push false T) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change push true (pre [false,true] (alternating k (push false (push false T))))=_
    change pre (rightWords [false]) (push true (alternating k (push false (push false T))))=_
    rw [ih,←preAppend,←rightWordsAppend]
    rfl

private theorem prefixTokenDigits (n k : Nat) (T : Side) :
    push true (qpPower n (alternating k (push false (push false T))))=
      pre (rightWords (sourceDigits n++List.replicate (k+1) false)) (push false T) := by
  induction n with
  | zero => exact prefixAlternatingDigits k T
  | succ n ih =>
    change push true (Q (P (qpPower n (alternating k (push false (push false T))))))=_
    change pre (rightWords [false,true,false]) (push true (qpPower n
      (alternating k (push false (push false T)))))=_
    rw [ih,←preAppend,←rightWordsAppend,sourceDigitsAppend,List.append_assoc]

theorem rightRunDigits (n k : Nat) (T : Side) :
    rightRun n k T=pre (rightWords (false::(sourceDigits n++List.replicate (k+1) false)))
      (push false T) := by
  unfold rightRun P
  change pre [true,false] (push true (qpPower n (alternating k (push false (push false T)))))=_
  rw [prefixTokenDigits]
  rfl

private theorem repeatedSourceLength (n : Nat) : (sourceDigits n).length=3*n := by
  induction n with
  | zero => decide
  | succ n ih => rw [sourceDigitsAppend,List.length_append,ih]; simp; omega

private theorem reverseTokens (n : Nat) : (sourceDigits n).reverse.map (! ·)=run101 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sourceDigitsAppend,List.reverse_append,List.map_append,ih]
    have C : ([false,true,false] : List Bool).reverse.map (! ·)=[true,false,true] := rfl
    rw [C]
    have com (n : Nat) : run101 n++[true,false,true]=[true,false,true]++run101 n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change ([true,false,true]++run101 n)++[true,false,true]=
          [true,false,true]++([true,false,true]++run101 n)
        rw [List.append_assoc,ih]
    rw [com]
    rfl

private theorem reverseZeros (n : Nat) : (List.replicate n false).reverse.map (! ·)=ones n := by
  rw [List.reverse_replicate,List.map_replicate]
  rfl

theorem depositRunDigits (n k : Nat) :
    pairDigits false (false::(sourceDigits n++List.replicate (k+1) false))=
      ones k++run101 n++[true,true] := by
  rw [List.replicate_succ',←List.append_assoc]
  change pairDigits false ((sourceDigits n++List.replicate k false)++[false])++[true]=_
  rw [pairDigitsLast,List.reverse_append,List.map_append,reverseZeros,reverseTokens]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem exactSweepTail (x : Bool) (vs : List Bool) (L T : Side) :
    zrun (2*(vs.length+1)+4) (a x L (pre (rightWords (vs++[false])) (push false T)))=
      some (d0 (pairPre (pairDigits x (vs++[false])) L) (push false T)) := by
  induction vs generalizing x L with
  | nil =>
    change zrun (2+4) (a x L (pre [true,false] (push false T)))=
      some (d0 (pre [false,!x] L) (push false T))
    rw [zrunAdd,rightPair,Option.bind_some]
    exact rightZero false _ _
  | cons b vs ih =>
    have E : 2*((b::vs).length+1)+4=2+(2*(vs.length+1)+4) := by simp; omega
    rw [E,zrunAdd]
    change (zrun 2 (a x L (pre [true,b] (pre (rightWords (vs++[false])) (push false T))))).bind
      (zrun (2*(vs.length+1)+4)) = _
    rw [rightPair,Option.bind_some,ih]
    change some (d0 (pairPre (pairDigits b (vs++[false])) (pre [false,!x] L)) (push false T))=
      some (d0 (pairPre (pairDigits b (vs++[false])++[!x]) L) (push false T))
    rw [pairPreAppend]
    rfl

theorem rightRunSweep (n k : Nat) (L T : Side) :
    zrun (6*n+2*k+8) (a false L (rightRun n k T))=
      some (d0 (pairPre (ones k++run101 n++[true,true]) L) (push false T)) := by
  let v := false::(sourceDigits n++List.replicate k false)
  have vs : v++[false]=false::(sourceDigits n++List.replicate (k+1) false) := by
    simp [v,List.replicate_succ',List.append_assoc]
  have C : 2*(v.length+1)+4=6*n+2*k+8 := by
    simp [v,repeatedSourceLength]
    omega
  have H := exactSweepTail false v L T
  rw [C,vs,←rightRunDigits,depositRunDigits] at H
  exact H

private theorem firstBirthKernel (L R : Side) :
    zrun 11 (d0 (pairPre [true,true,true,false,true] L) R)=
      some (a false (push true L) (P (Q (P R)))) := by rfl

private theorem firstStopKernel (L R : Side) :
    zrun 11 (d0 (pairPre [true,true,true,true] (push true L)) R)=
      some (d1 L (P (Q (P R)))) := by rfl

/-- The first-birth family: an arbitrarily long right suffix of
alternating pairs with two extra pairs leaves a single seam.
Exact literal length, both old tails opaque. -/
theorem firstBirthTransfer (n m : Nat) (L T : Side) :
    zrun (6*(n+1)+14*m+23) (a false L (rightRun (n+1) (3*m+2) T))=
      some (a false (residueLeft n L) (P (qpPower (m+1) (push false T)))) := by
  rw [show 6*(n+1)+14*m+23=(6*(n+1)+2*(3*m+2)+8)+(8*m+11) by omega,
    zrunAdd,rightRunSweep,Option.bind_some,onesAdd,List.append_assoc,List.append_assoc,pairPreAppend,
    zrunAdd,peelTriples,Option.bind_some]
  change zrun 11 (d0 (pairPre ([true,true,true,false,true]++(run101 n++[true,true])) L)
     (qpPower m (push false T)))=_
  rw [pairPreAppend,firstBirthKernel]
  rfl

/-- Without a QP group the same phase is a real D1 query when
the first old bit is one, with arbitrary farther tails. -/
theorem noGroupStop (m : Nat) (L T : Side) :
    zrun (14*m+23) (a false (push true L) (rightRun 0 (3*m+2) T))=
      some (d1 L (P (Q (P (qpPower m (push false T)))))) := by
  rw [show 14*m+23=(6*0+2*(3*m+2)+8)+(8*m+11) by omega,
    zrunAdd,rightRunSweep,Option.bind_some,onesAdd,List.append_assoc,List.append_assoc,pairPreAppend,
    zrunAdd,peelTriples,Option.bind_some]
  exact firstStopKernel _ _

#print axioms firstBirthTransfer
#print axioms noGroupStop

def groupLeft (L : Side) : Side := pre [false,true,false,false,false,true] L
def bankGroups (n : Nat) (L : Side) : Side := pairPre (run101 n) L
def tailBlock (R : Side) : Side := Q (P (alternating 3 R))
def tailBlocks : Nat → Side → Side
  | 0,R => R
  | n+1,R => tailBlock (tailBlocks n R)

private theorem bankGroupsStep (n : Nat) (L : Side) :
    bankGroups (n+1) L=groupLeft (bankGroups n L) := by
  unfold bankGroups
  rw [run101,pairPreAppend]
  rfl

private theorem bankGroupsSum (a b : Nat) (L : Side) :
    bankGroups (a+b) L=bankGroups a (bankGroups b L) := by
  induction a with
  | zero => simp [bankGroups,run101,pairPre]
  | succ a ih =>
    rw [Nat.succ_add,bankGroupsStep,ih,bankGroupsStep]

private theorem tailBlocksRight (n : Nat) (R : Side) :
    tailBlocks n (tailBlock R)=tailBlocks (n+1) R := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tailBlocks,tailBlocks,ih]

private theorem twoGroupsOpen (L R : Side) :
    zrun 39 (d0 (groupLeft (groupLeft L)) R)=
      some (d0 (pre [true,false,true] L) (P (alternating 3 R))) := by rfl

private theorem twoGroupsClosed (L R : Side) :
    zrun 44 (d0 (groupLeft (groupLeft L)) R)=some (d0 L (tailBlock R)) := by
  rw [show 44=39+5 by decide,zrunAdd,twoGroupsOpen,Option.bind_some]
  rfl

private theorem peelTwoGroups (m : Nat) (L R : Side) :
    zrun (44*m) (d0 (bankGroups (2*m) L) R)=some (d0 L (tailBlocks m R)) := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=2+2*m by omega,bankGroupsSum]
    change zrun (44*(m+1)) (d0 (groupLeft (groupLeft (bankGroups (2*m) L))) R)=_
    rw [show 44*(m+1)=44+44*m by omega,zrunAdd,twoGroupsClosed,Option.bind_some,
      ih,tailBlocksRight]

private theorem oneGroupAlign (L R : Side) :
    zrun 39 (d0 (groupLeft (alternating 2 L)) R)=
      some (d0 (push false L) (P (alternating 3 R))) := by rfl

private theorem tagGroupStep (L R : Side) :
    zrun 10 (d0 (pre [false,true] (groupLeft L)) R)=
      some (d0 (pre [false,true] L) (Q (P R))) := by rfl

private theorem taggedGroups (n : Nat) (L R : Side) :
    zrun (10*n) (d0 (pre [false,true] (bankGroups n L)) R)=
      some (d0 (pre [false,true] L) (qpPower n R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [bankGroupsStep,show 10*(n+1)=10+10*n by omega,zrunAdd,tagGroupStep,
      Option.bind_some,ih,BB6.F368.TailPhase.qpShift]

private theorem qqRightEof (r : Nat) : rightRun r 0 zeroSide=P (qpPower r zeroSide) := by
  unfold rightRun
  simp only [alternating,pushFalseZero]

private theorem rightEofBank (r : Nat) (L : Side) :
    zrun (6*r+8) (a false L (P (qpPower r zeroSide)))=
      some (d0 (bankGroups r (alternating 2 L)) zeroSide) := by
  have E := rightRunSweep r 0 L zeroSide
  rw [qqRightEof,show 6*r+2*0+8=6*r+8 by omega,show ones 0=[] from rfl,
    List.nil_append,pairPreAppend,pushFalseZero] at E
  exact E

private theorem residueLeftShape (n : Nat) (L : Side) :
    residueLeft n L=push true (bankGroups n (alternating 2 L)) := by
  unfold residueLeft bankGroups
  rw [pairPreAppend]
  rfl

/-- An odd number of right QP packets causes the second episode
to consume the entire deposited newborn seam. The old left is
left completely untouched at this D0 checkpoint. -/
theorem oddReturnErasesBirth (n m : Nat) (L : Side) :
    zrun (56*m+10*n+61)
      (a false (residueLeft n L) (P (qpPower (2*m+1) zeroSide)))=
      some (d0 L (qpPower (n+1) (P (alternating 3 (tailBlocks m zeroSide))))) := by
  rw [show 56*m+10*n+61=(6*(2*m+1)+8)+(44*m+(39+(10*n+8))) by omega,
    zrunAdd,rightEofBank,Option.bind_some,bankGroupsSum,zrunAdd,peelTwoGroups,Option.bind_some]
  change zrun (39+(10*n+8)) (d0 (groupLeft (alternating 2 (residueLeft n L)))
    (tailBlocks m zeroSide))=_
  rw [zrunAdd,oneGroupAlign,Option.bind_some,residueLeftShape]
  change zrun (10*n+8)
    (d0 (pre [false,true] (bankGroups n (alternating 2 L)))
      (P (alternating 3 (tailBlocks m zeroSide))))=_
  rw [zrunAdd,taggedGroups,Option.bind_some]
  change zrun 8 (d0 (pre [false,true,false,true,false,true] L) _) = _
  exact threePairs true L _

private theorem evenReturnOpenKernel (L R : Side) :
    zrun 57 (d0 (groupLeft (groupLeft (alternating 2 (push true L)))) R)=
      some (a false L (P (alternating 1 (tailBlock R)))) := by rfl

/-- An even number of right QP packets keeps the fresh seam for
one more fused episode, but exposes an exact right repair tag. -/
theorem evenReturnCarriesBirth (n m : Nat) (L : Side) :
    zrun (56*m+77)
      (a false (residueLeft n L) (P (qpPower (2*m+2) zeroSide)))=
      some (a false (bankGroups n (alternating 2 L))
        (P (alternating 1 (tailBlocks (m+1) zeroSide)))) := by
  rw [show 56*m+77=(6*(2*m+2)+8)+(44*m+57) by omega,zrunAdd,rightEofBank,
    Option.bind_some,bankGroupsSum,zrunAdd,peelTwoGroups,Option.bind_some,residueLeftShape]
  change zrun 57 (d0
    (groupLeft (groupLeft (alternating 2 (push true (bankGroups n (alternating 2 L))))))
    (tailBlocks m zeroSide))=_
  rw [evenReturnOpenKernel]
  rfl

#print axioms oddReturnErasesBirth
#print axioms evenReturnCarriesBirth

def thirdDigits (r : Nat) : List Bool :=
  List.flatten (List.replicate r [false,true,false,false,false,false])

def thirdBankDigits (r : Nat) : List Bool :=
  List.flatten (List.replicate r [true,true,true,true,false,true])

def bigLeft (L : Side) : Side := alternating 3 (groupLeft L)

def bigBank : Nat → Side → Side
  | 0,L => L
  | r+1,L => bigLeft (bigBank r L)

private theorem thirdDigitsStep (r : Nat) :
    thirdDigits (r+1)=[false,true,false,false,false,false]++thirdDigits r := by
  simp [thirdDigits,List.replicate_succ,List.flatten_cons]

private theorem prefixThirdDigits (r : Nat) :
    push true (tailBlocks r zeroSide)=pre (rightWords (thirdDigits r++[false])) zeroSide := by
  induction r with
  | zero =>
    change push true zeroSide = push true (push false zeroSide)
    rw [pushFalseZero]
  | succ r ih =>
    change push true (tailBlock (tailBlocks r zeroSide))=_
    change pre (rightWords [false,true,false,false,false,false])
      (push true (tailBlocks r zeroSide))=_
    rw [ih,←preAppend,←rightWordsAppend,thirdDigitsStep,List.append_assoc]

private theorem reverseThird (n : Nat) : (thirdDigits n).reverse.map (! ·)=thirdBankDigits n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [thirdDigitsStep,List.reverse_append,List.map_append,ih]
    have C : ([false,true,false,false,false,false] : List Bool).reverse.map (! ·)=
        [true,true,true,true,false,true] := rfl
    rw [C]
    have com (n : Nat) : thirdBankDigits n++[true,true,true,true,false,true]=
        [true,true,true,true,false,true]++thirdBankDigits n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change ([true,true,true,true,false,true]++thirdBankDigits n)++[true,true,true,true,false,true]=_
        rw [List.append_assoc,ih]
        rfl
    rw [com]
    rfl

private theorem thirdLength (r : Nat) : (thirdDigits r).length=6*r := by
  induction r with
  | zero => decide
  | succ r ih => rw [thirdDigitsStep,List.length_append,ih]; simp; omega

private theorem thirdBankFlat (r : Nat) (L : Side) : pairPre (thirdBankDigits r) L=bigBank r L := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change pairPre ([true,true,true,true,false,true]++thirdBankDigits r) L=_
    rw [pairPreAppend,ih]
    rfl

theorem thirdSweep (r : Nat) (L : Side) :
    zrun (12*r+10) (a false L (P (alternating 1 (tailBlocks r zeroSide))))=
      some (d0 (bigBank r (alternating 3 L)) zeroSide) := by
  let v := false::false::thirdDigits r
  have E := exactSweepTail false v L zeroSide
  have R : pre (rightWords (v++[false])) (push false zeroSide)=P (alternating 1 (tailBlocks r zeroSide)) := by
    rw [pushFalseZero,←show
      pre [true,false,true,false] (push true (tailBlocks r zeroSide))=
        P (alternating 1 (tailBlocks r zeroSide)) from rfl,prefixThirdDigits]
    rfl
  have C : 2*(v.length+1)+4=12*r+10 := by simp [v,thirdLength]; omega
  have D : pairDigits false (v++[false])=thirdBankDigits r++[true,true,true] := by
    rw [pairDigitsLast]
    simp only [v,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,reverseThird,
      List.append_assoc]
    rfl
  rw [R,C,D,pairPreAppend,thirdBankFlat,pushFalseZero] at E
  exact E

def pendingPrefix (tag : Bool) (L : Side) : Side :=
  if tag then pre [true,false,true] L else push false L

private theorem thirdBlockInit (L R : Side) :
    zrun 23 (d0 (bigLeft L) R)=some (d0 (push false L)
      (P (alternating 1 (Q (P R))))) := by rfl

private theorem thirdBlockZero (L R : Side) :
    zrun 60 (d0 (push false (bigLeft L)) (P R))=
      some (d0 (pre [true,false,true] L) (P (alternating 5 R))) := by rfl

private theorem thirdBlockTagged (L R : Side) :
    zrun 28 (d0 (pre [true,false,true] (bigLeft L)) (P R))=
      some (d0 (push false L) (P (alternating 1 (Q (P (Q (P R))))))) := by rfl

private theorem peelThirdPending (r : Nat) (tag : Bool) (L R : Side) :
    ∃ n b Q, zrun n (d0 (pendingPrefix tag (bigBank r L)) (P R))=
      some (d0 (pendingPrefix b L) (P Q)) := by
  induction r generalizing tag R with
  | zero => exact ⟨0,tag,R,rfl⟩
  | succ r ih =>
    cases tag
    · obtain ⟨n,b,T,E⟩ := ih true (alternating 5 R)
      refine ⟨60+n,b,T,?_⟩
      change zrun (60+n) (d0 (push false (bigLeft (bigBank r L))) (P R))=_
      rw [zrunAdd,thirdBlockZero,Option.bind_some]
      exact E
    · obtain ⟨n,b,T,E⟩ := ih false (alternating 1 (Q (P (Q (P R)))))
      refine ⟨28+n,b,T,?_⟩
      change zrun (28+n) (d0 (pre [true,false,true] (bigLeft (bigBank r L))) (P R))=_
      rw [zrunAdd,thirdBlockTagged,Option.bind_some]
      exact E

private theorem peelThirdBank (r : Nat) (L R : Side) :
    ∃ n tag T, zrun n (d0 (bigBank (r+1) L) R)=
      some (d0 (pendingPrefix tag L) (P T)) := by
  obtain ⟨n,tag,T,E⟩ := peelThirdPending r false L (alternating 1 (Q (P R)))
  refine ⟨23+n,tag,T,?_⟩
  change zrun (23+n) (d0 (bigLeft (bigBank r L)) R)=_
  rw [zrunAdd,thirdBlockInit,Option.bind_some]
  exact E

private theorem zeroAlternatingOne (L R : Side) :
    zrun 12 (d0 (push false (alternating 1 L)) (P R))=
      some (d0 (push false L) (P (alternating 1 R))) := by rfl

private theorem zeroAlternating (r : Nat) (L R : Side) :
    zrun (12*r) (d0 (push false (alternating r L)) (P R))=
      some (d0 (push false L) (P (alternating r R))) := by
  induction r generalizing R with
  | zero => rfl
  | succ r ih =>
    rw [show 12*(r+1)=12+12*r by omega,zrunAdd]
    change (zrun 12 (d0 (push false (alternating 1 (alternating r L))) (P R))).bind _=_
    rw [zeroAlternatingOne,Option.bind_some,ih,←alternatingAdd]

private theorem tailBlocksEndsQP (r : Nat) (R : Side) :
    ∃ T, tailBlocks r (Q (P R))=Q (P T) := by
  cases r
  · exact ⟨R,rfl⟩
  · exact ⟨_,rfl⟩

private theorem directSeamErase (L R : Side) :
    zrun 13 (d0 (alternating 2 (push true L)) (Q (P R)))=
      some (a false L (pre [true,false,true,false,true] (Q (P R)))) := by rfl

private theorem directZeroGroup (L R : Side) :
    zrun 29 (d0 (push false (groupLeft L)) (P R))=
      some (d0 L (Q (P (alternating 2 R)))) := by rfl

#print axioms thirdSweep

private theorem cleanCutTail {w : List Bool} {L : Side} (H : ¬Has11 (pre w L)) : ¬Has11 L := by
  rintro ⟨i,a,b⟩
  apply H
  exact ⟨w.length+i,by rwa [preIndex],
    by rw [show w.length+i+1=w.length+(i+1) by omega,preIndex]; exact b⟩

private theorem cleanZeroPrefix {L : Side} (H : ¬Has11 L) : ¬Has11 (push false L) := by
  rintro ⟨i,a,b⟩
  cases i with
  | zero => cases a
  | succ i => exact H ⟨i,a,b⟩

private theorem cleanOldTail {L : Side} (H : ¬Has11 (push true L)) : ¬Has11 L :=
  cleanCutTail (w:=[true]) H

private theorem finiteZeroPrefix {L : Side} (H : FiniteSide L) : FiniteSide (push false L) := by
  obtain ⟨n,h⟩ := H
  refine ⟨n+1,?_⟩
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

private theorem cleanThinLeave (m : BB6.F368.ThinGate.Mode) (L R : Side)
    (fl : FiniteSide L) (cl : ¬Has11 L) :
    ∃ n c, 0<n ∧ zrun n (d0 L (m.right R))=some c ∧
      BB6.F368.ThinGate.Leaves c ∧ ¬Has11 c.l := by
  have safe : ∀ n, BB6.F368.ThinGate.feed n (.start m) L≠.hit := by
    intro n
    exact BB6.F368.CleanSeam.noD1AfterClean (.start m) L cl
      (by intro bad; cases bad) (by intro bad; cases bad) n
  obtain ⟨w,E⟩ := BB6.F368.WideGate.finitePre fl
  have C := BB6.F368.ThinGate.feedPrefix w (.start m) zeroSide 9
  have H : BB6.F368.ThinGate.feed (w.length+9) (.start m) L=.exit := by
    rcases BB6.F368.ThinGate.zerosResolve (w.foldl BB6.F368.ThinGate.readBit (.start m)) with hit|leave
    · exfalso
      apply safe (w.length+9)
      rw [E,C]
      exact hit
    · rw [E,C]
      exact leave
  have t := BB6.F368.ThinGate.exitImpliesLeave _ m L H
  obtain ⟨n,c,np,R,leaves,cut⟩ := BB6.F368.FirstExit.thinFirstCut t R
  obtain ⟨p,V,_,eq,out,_,_⟩ := cut
  have cv : ¬Has11 V := by rw [eq] at cl; exact cleanCutTail cl
  refine ⟨n,c,np,R,leaves,?_⟩
  rcases out with h|h
  · rw [h]; exact cv
  · rw [h]; exact cleanZeroPrefix cv

private theorem plainGroupsRepair (n : Nat) (L R : Side)
    (fl : FiniteSide (push true L)) (cl : ¬Has11 (push true L)) :
    ∃ t c, 0<t ∧ zrun t (d0 (bankGroups n (alternating 2 (push true L))) (Q (P R)))=some c ∧
      BB6.F368.ThinGate.Leaves c ∧ ¬Has11 c.l := by
  let k := n/2
  rcases Nat.mod_two_eq_zero_or_one n with ev|od
  · have eq : n=2*k := by dsimp [k]; omega
    obtain ⟨T,RR⟩ := tailBlocksEndsQP k R
    refine ⟨44*k+13,a false L (pre [true,false,true,false,true] (Q (P T))),
      by omega,?_,⟨rfl,Or.inl rfl⟩,cleanOldTail cl⟩
    rw [eq,zrunAdd,peelTwoGroups,Option.bind_some,RR,directSeamErase]
  · have eq : n=2*k+1 := by dsimp [k]; omega
    obtain ⟨t,c,tp,H,E,U⟩ := cleanThinLeave .p (push false (push true L))
      (alternating 3 (tailBlocks k (Q (P R)))) (finiteZeroPrefix fl) (cleanZeroPrefix cl)
    refine ⟨44*k+39+t,c,by omega,?_,E,U⟩
    rw [eq,bankGroupsSum,show 44*k+39+t=44*k+(39+t) by omega,
      zrunAdd,peelTwoGroups,Option.bind_some,zrunAdd]
    change (zrun 39 (d0 (groupLeft (alternating 2 (push true L)))
      (tailBlocks k (Q (P R))))).bind _=_
    rw [oneGroupAlign,Option.bind_some]
    exact H

private theorem zeroGroupsRepair (n : Nat) (L R : Side)
    (fl : FiniteSide (push true L)) (cl : ¬Has11 (push true L)) :
    ∃ t c, 0<t ∧ zrun t (d0 (push false (bankGroups n (alternating 2 (push true L)))) (P R))=some c ∧
      BB6.F368.ThinGate.Leaves c ∧ ¬Has11 c.l := by
  cases n with
  | zero =>
    obtain ⟨n,c,np,E,H,F⟩ := cleanThinLeave .p (push false (push true L))
      (alternating 2 R) (finiteZeroPrefix fl) (cleanZeroPrefix cl)
    refine ⟨24+n,c,by omega,?_ ,H,F⟩
    change zrun (24+n) (d0 (push false (alternating 2 (push true L))) (P R))=_
    rw [zrunAdd,zeroAlternating 2,Option.bind_some]
    exact E
  | succ n =>
    obtain ⟨t,c,tp,E,H,F⟩ := plainGroupsRepair n L (alternating 2 R) fl cl
    refine ⟨29+t,c,by omega,?_,H,F⟩
    rw [bankGroupsStep,zrunAdd,directZeroGroup,Option.bind_some]
    exact E

private theorem taggedDropBoth (L R : Side) :
    zrun 13 (d0 (pre [true,false,true] (alternating 3 L)) (P R))=
       some (d0 L (Q (P (Q (P R))))) := by rfl

private theorem taggedGroupsRepair (n : Nat) (L R : Side)
    (fl : FiniteSide (push true L)) (cl : ¬Has11 (push true L)) :
    ∃ t c, 0<t ∧ zrun t (d0 (pre [true,false,true]
      (alternating 3 (bankGroups n (alternating 2 (push true L))))) (P R))=some c ∧
      BB6.F368.ThinGate.Leaves c ∧ ¬Has11 c.l := by
  obtain ⟨t,c,tp,E,H,F⟩ := plainGroupsRepair n L (Q (P R)) fl cl
  refine ⟨13+t,c,by omega,?_,H,F⟩
  rw [zrunAdd,taggedDropBoth,Option.bind_some]
  exact E

/-- After an even second bank, the next fused episode clears
the retained newborn pair, with arbitrary finite clean old left. -/
theorem thirdReturnRestoresClean (n m : Nat) (L : Side)
    (fl : FiniteSide (push true L)) (cl : ¬Has11 (push true L)) :
    ∃ t c, 0<t ∧
      zrun t (a false (bankGroups n (alternating 2 (push true L)))
        (P (alternating 1 (tailBlocks (m+1) zeroSide))))=some c ∧
      BB6.F368.ThinGate.Leaves c ∧ ¬Has11 c.l := by
  let W := bankGroups n (alternating 2 (push true L))
  obtain ⟨k,tag,R,E⟩ := peelThirdBank m (alternating 3 W) zeroSide
  have z := thirdSweep (m+1) W
  cases tag
  · have openBank :
        zrun (k+36) (d0 (bigBank (m+1) (alternating 3 W)) zeroSide)=
          some (d0 (push false W) (P (alternating 3 R))) := by
      rw [zrunAdd,E,Option.bind_some]
      exact zeroAlternating 3 W R
    obtain ⟨t,c,p,H,J,K⟩ := zeroGroupsRepair n L (alternating 3 R) fl cl
    exact ⟨12*(m+1)+10+((k+36)+t),c,by omega,
      by rw [zrunAdd,z,Option.bind_some,zrunAdd,openBank,Option.bind_some]; exact H,J,K⟩
  · obtain ⟨t,c,p,H,J,K⟩ := taggedGroupsRepair n L R fl cl
    exact ⟨12*(m+1)+10+(k+t),c,by omega,
      by rw [zrunAdd,z,Option.bind_some,zrunAdd,E,Option.bind_some]; exact H,J,K⟩

/-- Prepared births in this entire right family are repaired,
with no restriction on the finite clean old left except its
leading marked one. The new pair is not an absorbing hazard. -/
theorem birthFamilyRestoresClean (n m : Nat) (L : Side)
    (fl : FiniteSide (push true L)) (cl : ¬Has11 (push true L)) :
    ∃ t c, (6*(n+1)+14*m+23)<t ∧
      zrun t (a false (push true L) (rightRun (n+1) (3*m+2) zeroSide))=some c ∧
      BB6.F368.ThinGate.Leaves c ∧ ¬Has11 c.l := by
  have B := firstBirthTransfer n m (push true L) zeroSide
  rw [pushFalseZero] at B
  let startTime := 6*(n+1)+14*m+23
  rcases Nat.mod_two_eq_zero_or_one m with ev|od
  · let r := m/2
    have eq : m+1=2*r+1 := by dsimp [r]; omega
    have E := oddReturnErasesBirth n r (push true L)
    obtain ⟨t,c,tp,H,J,K⟩ := cleanThinLeave .qp (push true L)
      (qpPower n (P (alternating 3 (tailBlocks r zeroSide)))) fl cl
    refine ⟨startTime+((56*r+10*n+61)+t),c,by dsimp [startTime]; omega,?_,J,K⟩
    rw [zrunAdd,B,Option.bind_some,eq,zrunAdd,E,Option.bind_some]
    exact H
  · let r := m/2
    have eq : m+1=2*r+2 := by dsimp [r]; omega
    have E := evenReturnCarriesBirth n r (push true L)
    obtain ⟨t,c,tp,H,J,K⟩ := thirdReturnRestoresClean n r L fl cl
    refine ⟨startTime+((56*r+77)+t),c,by dsimp [startTime]; omega,?_,J,K⟩
    rw [zrunAdd,B,Option.bind_some,eq,zrunAdd,E,Option.bind_some]
    exact H

#print axioms thirdReturnRestoresClean
#print axioms birthFamilyRestoresClean

def groupWord (n : Nat) : List Bool :=
  List.flatten (List.replicate n [false,true,false,false,false,true])

private theorem groupWordLength (n : Nat) : (groupWord n).length=6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ([false,true,false,false,false,true]++groupWord n).length=6*(n+1)
    rw [List.length_append,ih]
    simp
    omega

private theorem bankGroupsWord (n : Nat) (L : Side) : bankGroups n L=pre (groupWord n) L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bankGroupsStep,ih]
    change pre [false,true,false,false,false,true] (pre (groupWord n) L)=
      pre ([false,true,false,false,false,true]++groupWord n) L
    rw [preAppend]

/-- The immediate output really is dirty; repair is not simply a
widened proof of the old invariant. The index is head-relative. -/
theorem freshBirthOffset (n : Nat) (L : Side) (lead : L 0=true) :
    AdjAt (residueLeft n L) (6*n+4) := by
  let stem := true::(groupWord n++[false,true,false])
  have width : stem.length=6*n+4 := by
    simp [stem,groupWordLength]
  have E : residueLeft n L=pre stem (push true L) := by
    rw [residueLeftShape,bankGroupsWord]
    change push true (pre (groupWord n) (pre [false,true,false] (push true L)))=_
    rw [←preAppend]
    rfl
  rw [E,←width]
  exact ⟨by rw [show stem.length=stem.length+0 by omega,preIndex]; rfl,
    by rw [preIndex]; exact lead⟩

open BB6.F368.CleanSeam (SeamGuard cleanGuardReturn)
open BB6.F368.ShortestRich (Qualified qualifiedLong RawCut)
open BB6.F368.FusedBoundary (exitPrefix exitTag)
open BB6.F368.FusedFlatRank (firstRich firstRichAt28)
open BB6.F368.ThinGate (Leaves)
open BB6.F368.FusedBoundary (familyDefined)

/-- These are the clean anchors whose very next fused episode may
introduce the one newborn seam demonstrated above. The repair
certificate is allowed to bypass that dirty intermediate state. -/
def Repairable (c : Zip) : Prop :=
  ∃ n m L, FiniteSide (push true L) ∧ ¬Has11 (push true L) ∧
    c=a false (push true L) (rightRun (n+1) (3*m+2) zeroSide)

theorem repairableReturns (c : Zip) (h : Repairable c) :
    ∃ n d, 0<n ∧ zrun n c=some d ∧ Leaves d ∧ ¬Has11 d.l := by
  obtain ⟨n,m,L,fl,cl,rfl⟩ := h
  obtain ⟨t,d,p,run,leaves,clean⟩ := birthFamilyRestoresClean n m L fl cl
  exact ⟨t,d,by omega,run,leaves,clean⟩

/-- A6-style positive-time closure with a repair allowance. The
normal branch uses the exact successful cut; the repair branch can
cover the entire clean-to-dirty-to-clean excursion. Publication of
this interface does not supply an inductive family. -/
structure RepairCertificate (F : Zip → Prop) : Prop where
  seed : F firstRich
  qualified : ∀ c, F c → Qualified c
  clean : ∀ c, F c → ¬Has11 c.l
  route : ∀ c, F c → SeamGuard c.bit c.l c.r ∨ Repairable c
  normal : ∀ c d n, F c → 0<n → zrun n c=some d →
    Qualified d → ¬Has11 d.l → RawCut c.bit c.l c.r d.l → F d
  repaired : ∀ c d n, F c → Repairable c → 0<n → zrun n c=some d →
    Leaves d → ¬Has11 d.l → F d

theorem blankDefinedOfRepairCertificate (F : Zip→Prop) (h : RepairCertificate F) (n : Nat) :
    ∃ c, BB6.F368.RawFour.run n BB6.F368.RawFour.blank=some c := by
  have next : ∀ c, F c → ∃ k d, 0<k ∧ zrun k c=some d ∧ F d := by
    intro c inF
    rcases h.route c inF with safe|fix
    · have Q := h.qualified c inF
      have tag := qualifiedLong Q
      have clean := h.clean c inF
      obtain ⟨exit,hr,fl,fr,_,_⟩ := Q
      have pre := exitPrefix exit
      cases c with
      | mk q x L R =>
        have E : q=.a := (exitTag exit).1
        subst q
        obtain ⟨k,d,p,e,Qd,cD,cut⟩ := cleanGuardReturn x L R tag fl fr pre hr clean safe
        exact ⟨k,d,p,e,h.normal _ _ _ inF p e Qd cD cut⟩
    · obtain ⟨k,d,p,e,leaves,clean⟩ := repairableReturns c fix
      exact ⟨k,d,p,e,h.repaired _ _ _ inF fix p e leaves clean⟩
  have Z : ∃ t, zrun n (readRaw BB6.F368.RawFour.blank)=some t := by
    by_cases q : n≤28
    · have h28 := firstRichAt28
      rw [show 28=n+(28-n) by omega,zrunAdd] at h28
      cases h' : zrun n (readRaw BB6.F368.RawFour.blank) with
      | none => simp [h'] at h28
      | some v => exact ⟨v,rfl⟩
    · obtain ⟨v,k⟩ := familyDefined F next h.seed (n-28)
      refine ⟨v,?_⟩
      rw [show n=28+(n-28) by omega,zrunAdd,firstRichAt28,Option.bind_some]
      exact k
  obtain ⟨t,Z⟩ := Z
  rw [zrunRefines] at Z
  cases e : BB6.F368.RawFour.run n BB6.F368.RawFour.blank with
  | none => simp [e] at Z
  | some c => exact ⟨c,rfl⟩

#print axioms freshBirthOffset
#print axioms repairableReturns
#print axioms blankDefinedOfRepairCertificate

def rightRunWithLast (n k : Nat) (b : Bool) (T : Side) : Side :=
  P (qpPower n (alternating k (push b (push false T))))

private theorem prefixAlternatingWithLast (k : Nat) (b : Bool) (T : Side) :
    push true (alternating k (push b (push false T)))=
      pre (rightWords (List.replicate k false++[b])) (push false T) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change push true (pre [false,true] (alternating k (push b (push false T))))=_
    change pre (rightWords [false]) (push true (alternating k (push b (push false T))))=_
    rw [ih,←preAppend,←rightWordsAppend]
    rfl

private theorem prefixTokenWithLast (n k : Nat) (b : Bool) (T : Side) :
    push true (qpPower n (alternating k (push b (push false T))))=
      pre (rightWords (sourceDigits n++List.replicate k false++[b])) (push false T) := by
  induction n with
  | zero => exact prefixAlternatingWithLast k b T
  | succ n ih =>
    change push true (Q (P (qpPower n (alternating k (push b (push false T))))))=_
    change pre (rightWords [false,true,false]) (push true (qpPower n
      (alternating k (push b (push false T)))))=_
    rw [ih,←preAppend,←rightWordsAppend,sourceDigitsAppend]
    simp only [List.append_assoc]

theorem rightRunLastDigits (n k : Nat) (b : Bool) (T : Side) :
    rightRunWithLast n k b T=pre (rightWords (false::((sourceDigits n++List.replicate k false)++[b])))
      (push false T) := by
  unfold rightRunWithLast P
  change pre [true,false] (push true (qpPower n (alternating k (push b (push false T)))))=_
  rw [prefixTokenWithLast]
  rfl

private theorem depositDigitsLast (n k : Nat) (b : Bool) :
    pairDigits false (false::((sourceDigits n++List.replicate k false)++[b]))=
      ones k++run101 n++[true,true] := by
  change pairDigits false ((sourceDigits n++List.replicate k false)++[b])++[true]=_
  rw [pairDigitsLast,List.reverse_append,List.map_append,reverseZeros,reverseTokens]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem exactSweepWithLast (x b : Bool) (vs : List Bool) (L T : Side) :
    zrun (2*(vs.length+1)+(if b then 2 else 4))
      (a x L (pre (rightWords (vs++[b])) (push false T)))=
      some (d0 (pairPre (pairDigits x (vs++[b])) L) (push false T)) := by
  induction vs generalizing x L with
  | nil =>
    change zrun (2+(if b then 2 else 4)) (a x L (pre [true,b] (push false T)))=
      some (d0 (pre [false,!x] L) (push false T))
    rw [zrunAdd,rightPair,Option.bind_some]
    exact rightZero b _ _
  | cons c vs ih =>
    have E : 2*((c::vs).length+1)+(if b then 2 else 4)=2+(2*(vs.length+1)+(if b then 2 else 4)) := by
      simp only [List.length_cons]
      omega
    rw [E,zrunAdd]
    change (zrun 2 (a x L (pre [true,c] (pre (rightWords (vs++[b])) (push false T))))).bind
      (zrun (2*(vs.length+1)+(if b then 2 else 4))) = _
    rw [rightPair,Option.bind_some,ih]
    change some (d0 (pairPre (pairDigits c (vs++[b])) (pre [false,!x] L)) (push false T))=
      some (d0 (pairPre (pairDigits c (vs++[b])++[!x]) L) (push false T))
    rw [pairPreAppend]
    rfl

theorem rightRunLastSweep (n k : Nat) (b : Bool) (L T : Side) :
    zrun (6*n+2*k+4+(if b then 2 else 4)) (a false L (rightRunWithLast n k b T))=
      some (d0 (pairPre (ones k++run101 n++[true,true]) L) (push false T)) := by
  let v := false::(sourceDigits n++List.replicate k false)
  have vs : v++[b]=false::((sourceDigits n++List.replicate k false)++[b]) := rfl
  have C : 2*(v.length+1)+(if b then 2 else 4)=6*n+2*k+4+(if b then 2 else 4) := by
    simp [v,repeatedSourceLength]
    omega
  have H := exactSweepWithLast false b v L T
  rw [C,vs,←rightRunLastDigits,depositDigitsLast] at H
  exact H

theorem lastOneBirthTransfer (n m : Nat) (L T : Side) :
    zrun (6*(n+1)+14*m+21) (a false L (rightRunWithLast (n+1) (3*m+2) true T))=
      some (a false (residueLeft n L) (P (qpPower (m+1) (push false T)))) := by
  have S := rightRunLastSweep (n+1) (3*m+2) true L T
  change zrun (6*(n+1)+2*(3*m+2)+4+2) _=_ at S
  rw [show 6*(n+1)+14*m+21=(6*(n+1)+2*(3*m+2)+4+2)+(8*m+11) by omega,
    zrunAdd,S,Option.bind_some,onesAdd,List.append_assoc,List.append_assoc,pairPreAppend,
    zrunAdd,peelTriples,Option.bind_some]
  change zrun 11 (d0 (pairPre ([true,true,true,false,true]++(run101 n++[true,true])) L)
    (qpPower m (push false T)))=_
  rw [pairPreAppend,firstBirthKernel]
  rfl

private theorem afterLastOneBoot (r : Nat) (L : Side) :
    zrun (16*r+18) (a false L (P (qpPower r (alternating 1 zeroSide))))=
      some (d0 L (qpPower (r+1) zeroSide)) := by
  have S := rightRunSweep r 1 L zeroSide
  rw [show rightRun r 1 zeroSide=P (qpPower r (alternating 1 zeroSide)) by simp [rightRun,pushFalseZero],
    show 6*r+2*1+8=6*r+10 by omega,pushFalseZero] at S
  have B : pairPre (ones 1++run101 r++[true,true]) L=
      pre [false,true] (bankGroups r (alternating 2 L)) := by
    change pairPre (true::(run101 r++[true,true])) L=_
    change pre [false,true] (pairPre (run101 r++[true,true]) L)=_
    rw [pairPreAppend]
    rfl
  rw [B] at S
  rw [show 16*r+18=(6*r+10)+(10*r+8) by omega,zrunAdd,S,Option.bind_some,
    zrunAdd,taggedGroups,Option.bind_some]
  exact threePairs true L _

private theorem peelFatalOne (n : Nat) (L R : Side) :
    zrun 8 (d0 (residueLeft (n+1) L) R)=some (a false (residueLeft n L) (P (Q R))) := by
  rw [residueLeftShape (n+1),residueLeftShape n,bankGroupsStep]
  rfl

private theorem stopFatalOne (L R : Side) :
    zrun 8 (d0 (residueLeft 0 (push true L)) R)=some (d1 L (P (Q R))) := by rfl

private theorem nextFatalBank (r : Nat) (L : Side) :
    zrun 16 (a false L (P (Q (qpPower (r+1) zeroSide))))=
      some (d0 L (qpPower (r+2) zeroSide)) := by
  have first : zrun 8 (a false L (P (Q (qpPower (r+1) zeroSide))))=
      some (d0 (alternating 3 L) (qpPower (r+1) zeroSide)) := by
    change zrun 8 (a false L (pre [true,false,true,false,true,true,false,true,true,true,false,true] (qpPower r zeroSide)))=_
    rfl
  rw [show 16=8+8 by decide,zrunAdd,first,Option.bind_some]
  exact threePairs true L _

private theorem fatalChain (n r : Nat) (L : Side) :
    zrun (24*n+8) (d0 (residueLeft n (push true L)) (qpPower (r+1) zeroSide))=
      some (d1 L (P (Q (qpPower (r+n+1) zeroSide)))) := by
  induction n generalizing r with
  | zero =>
    rw [show 24*0+8=8 by decide,Nat.add_zero,stopFatalOne]
  | succ n ih =>
    rw [show 24*(n+1)+8=8+(16+(24*n+8)) by omega,zrunAdd,peelFatalOne,
      Option.bind_some,zrunAdd,nextFatalBank,Option.bind_some]
    rw [show r+2=(r+1)+1 by omega,ih,show r+1+n+1=r+(n+1)+1 by omega]

/-- Replacing the zero right delimiter tail with an extra P
is fatal for the same unbounded family, even though its first
new left pair is identical to the just-proved repaired family.
This is a prepared-input theorem, not blank reachability. -/
theorem birthFamilyWithFinalPStops (n m : Nat) (L : Side) :
    zrun (30*(n+1)+30*m+39)
      (a false (push true L) (rightRunWithLast (n+1) (3*m+2) true (push true zeroSide)))=
      some (d1 L (P (Q (qpPower (m+n+2) zeroSide)))) := by
  rw [show 30*(n+1)+30*m+39=(6*(n+1)+14*m+21)+(16*(m+1)+18+(24*n+8)) by omega,
    zrunAdd,lastOneBirthTransfer,Option.bind_some,zrunAdd]
  change (zrun (16*(m+1)+18)
    (a false (residueLeft n (push true L)) (P (qpPower (m+1) (alternating 1 zeroSide))))).bind _=_
  rw [afterLastOneBoot,Option.bind_some,show m+1+1=(m+1)+1 from rfl,fatalChain,
    show m+1+n+1=m+n+2 by omega]

#print axioms lastOneBirthTransfer
#print axioms birthFamilyWithFinalPStops

/-- The same separated delimiter with final data one is two literal
moves faster. This is the zero-group limit of the fatal family. -/
theorem noGroupStopLastOne (m : Nat) (L T : Side) :
    zrun (14*m+21) (a false (push true L) (rightRunWithLast 0 (3*m+2) true T))=
      some (d1 L (P (Q (P (qpPower m (push false T)))))) := by
  have S := rightRunLastSweep 0 (3*m+2) true (push true L) T
  change zrun (6*0+2*(3*m+2)+4+2) _=_ at S
  rw [show 14*m+21=(6*0+2*(3*m+2)+4+2)+(8*m+11) by omega,
    zrunAdd,S,Option.bind_some,onesAdd,List.append_assoc,List.append_assoc,pairPreAppend,
    zrunAdd,peelTriples,Option.bind_some]
  exact firstStopKernel _ _

#print axioms noGroupStopLastOne

open BB6.F368.RightLanguage (Lang Good run step Even evenWords sinkNo)

private theorem sideSuffixLanguage (q : BB6.F368.RightLanguage.S) (p w : List Bool) (T : Side)
    (E : pre p T=pre w zeroSide) (G : Good (run q w)) :
    T=zeroSide ∨ ∃ u, T=pre u zeroSide ∧ Good (run (run q p) u) := by
  induction p generalizing q w with
  | nil => exact Or.inr ⟨w,E,G⟩
  | cons a p ih =>
    cases w with
    | nil =>
      apply Or.inl
      funext i
      have F := congrFun E ((a::p).length+i)
      change pre (a::p) T ((a::p).length+i)=zeroSide ((a::p).length+i) at F
      rw [preIndex] at F
      exact F
    | cons b w =>
      have B : a=b := congrFun E 0
      subst b
      exact ih (step q a) w (congrArg pop E) G

private theorem zeroDataSink (q : BB6.F368.RightLanguage.S) (E : Even q) :
    run q [true,false,false]=.s1 := by
  cases q <;> simp_all [Even,run,step,List.foldl]

/-- At the end of the right pair scan, a final zero data bit
followed by the zero delimiter can have only the implicit zero
tail. An arbitrary nonzero tail is forbidden by the nine-state
right-language certificate. -/
theorem rightZeroDataForcesEof (vs : List Bool) (T : Side)
    (h : Lang (pre (rightWords (vs++[false])) (push false T))) : T=zeroSide := by
  let p := rightWords vs++[true,false,false]
  have E : pre (rightWords (vs++[false])) (push false T)=pre p T := by
    rw [rightWordsAppend]
    change pre (rightWords vs++[true,false]) (pre [false] T)=_
    rw [←preAppend]
    simp [p,List.append_assoc]
  obtain ⟨w,B,G⟩ := h
  have B' : pre p T=pre w zeroSide := E.symm.trans B
  rcases sideSuffixLanguage .s0 p w T B' G with zero|⟨u,_,good⟩
  · exact zero
  · have S : run .s0 p=.s1 := by
      change List.foldl step .s0 (rightWords vs++[true,false,false])=_
      rw [List.foldl_append]
      exact zeroDataSink _ (evenWords .s0 (Or.inl rfl) vs)
    rw [S] at good
    exact False.elim (sinkNo u good)

theorem repairValidZeroData (n m : Nat) (L T : Side)
    (fl : FiniteSide (push true L)) (cl : ¬Has11 (push true L))
    (right : Lang (rightRunWithLast (n+1) (3*m+2) false T)) :
    ∃ t c, 6*(n+1)+14*m+23<t ∧
      zrun t (a false (push true L) (rightRunWithLast (n+1) (3*m+2) false T))=some c ∧
      Leaves c ∧ ¬Has11 c.l := by
  have R := right
  rw [rightRunLastDigits] at R
  change Lang (pre (rightWords
    ((false::(sourceDigits (n+1)++List.replicate (3*m+2) false))++[false])) (push false T)) at R
  have T0 := rightZeroDataForcesEof _ T R
  subst T
  exact birthFamilyRestoresClean n m L fl cl

#print axioms rightZeroDataForcesEof
#print axioms repairValidZeroData
theorem queriedD1Undefined (L R : Side) : tick (d1 L R)=none := rfl
#print axioms queriedD1Undefined
/-- After a separated right run, every extra triple of A packets
is consumed before the old-left-dependent part of the transfer. -/
theorem trailingTripleBoot (r j : Nat) (L : Side) :
    zrun (16*r+18+14*j)
      (a false L (P (qpPower r (alternating (3*j+1) zeroSide)))) =
      some (d0 L (qpPower (r+j+1) zeroSide)) := by
  have E := rightRunSweep r (3*j+1) L zeroSide
  rw [show rightRun r (3*j+1) zeroSide =
      P (qpPower r (alternating (3*j+1) zeroSide)) by simp [rightRun,pushFalseZero],
      pushFalseZero,onesAdd] at E
  have ES : (ones (3*j)++ones 1)++run101 r++[true,true] =
      ones (3*j)++(ones 1++run101 r++[true,true]) := by simp only [List.append_assoc]
  rw [ES,pairPreAppend] at E
  have B : pairPre (ones 1++run101 r++[true,true]) L =
      pre [false,true] (bankGroups r (alternating 2 L)) := by
    change pre [false,true] (pairPre (run101 r++[true,true]) L)=_
    rw [pairPreAppend]
    rfl
  change zrun (6*r+2*(3*j+1)+8)
    (a false L (P (qpPower r (alternating (3*j+1) zeroSide)))) =
    some (d0 (pairPre (ones (3*j)) (pairPre (ones 1++run101 r++[true,true]) L)) zeroSide) at E
  rw [show 16*r+18+14*j=(6*r+2*(3*j+1)+8)+(8*j+(10*r+8)) by omega,
    zrunAdd,E,Option.bind_some,zrunAdd,peelTriples,Option.bind_some,B,
    zrunAdd,taggedGroups,Option.bind_some,powAppend]
  exact threePairs true L _

def separatedAlternating (n m j : Nat) : Side :=
  rightRunWithLast n (3*m+2) true (push true (alternating j zeroSide))

/-- The extra right A triples preserve the fatal branch but
increase the exact clock. The old left suffix remains symbolic. -/
theorem separatedTripleStops (n m j : Nat) (L : Side) :
    zrun (30*(n+1)+30*m+39+14*j)
      (a false (push true L) (separatedAlternating (n+1) m (3*j))) =
      some (d1 L (P (Q (qpPower (m+j+n+2) zeroSide)))) := by
  unfold separatedAlternating
  rw [show 30*(n+1)+30*m+39+14*j =
      (6*(n+1)+14*m+21)+((16*(m+1)+18+14*j)+(24*n+8)) by omega,
    zrunAdd,lastOneBirthTransfer,Option.bind_some,zrunAdd]
  change ((zrun (16*(m+1)+18+14*j)
    (a false (residueLeft n (push true L))
      (P (qpPower (m+1) (alternating 1 (alternating (3*j) zeroSide)))))).bind _) = _
  rw [←alternatingAdd 1 (3*j),show 1+3*j=3*j+1 by omega,trailingTripleBoot,Option.bind_some,
    show m+1+j+1=(m+j+1)+1 by omega,fatalChain,
    show m+j+1+n+1=m+j+n+2 by omega]

/-- Same fatal left-strip, but with arbitrary farther right tape
after an initial K. No zero/end-of-tape premise on that tail. -/
private theorem fatalChainFramed (n : Nat) (L R : Side) :
    zrun (24*n+8) (d0 (residueLeft n (push true L)) (Q (P R))) =
      some (d1 L (P (Q (qpPower (n+1) R)))) := by
  induction n generalizing R with
  | zero => exact stopFatalOne L (Q (P R))
  | succ n ih =>
    rw [show 24*(n+1)+8=8+(16+(24*n+8)) by omega,zrunAdd,peelFatalOne,
      Option.bind_some,zrunAdd]
    have route (U T : Side) :
        zrun 16 (a false U (P (Q (Q (P T))))) =
          some (d0 U (Q (P (Q (P T))))) := by
      have E : zrun 8 (a false U (P (Q (Q (P T))))) =
          some (d0 (alternating 3 U) (Q (P T))) := rfl
      rw [show (16:Nat)=8+8 by decide,zrunAdd,E,Option.bind_some]
      exact threePairs true U _
    rw [route,Option.bind_some,ih]
    simp only [BB6.F368.TailPhase.qpShift]

/-- After the first new left pair, an extra odd A-block
of size 1 mod 6 forms a second pair. The odd repair clears
only the new overlay and exposes the previous fatal ribbon. -/
theorem separatedDoubleBirthStops (n m j : Nat) (L : Side) :
    zrun (30*(n+1)+30*m+95+84*j)
      (a false (push true L) (separatedAlternating (n+1) m (6*j+1))) =
      some (d1 L (P (Q (qpPower (n+1)
        (qpPower m (P (alternating 3 (tailBlocks j zeroSide)))))))) := by
  unfold separatedAlternating
  rw [show 30*(n+1)+30*m+95+84*j =
      (6*(n+1)+14*m+21)+((6*(m+1)+14*(2*j)+23)+((56*j+10*m+61)+(24*n+8))) by omega,
    zrunAdd,lastOneBirthTransfer,Option.bind_some,zrunAdd]
  have E : alternating 1 (alternating (6*j+1) zeroSide)=
      alternating (3*(2*j)+2) (push false (push false zeroSide)) := by
    rw [←alternatingAdd 1 (6*j+1),pushFalseZero,pushFalseZero,show 1+(6*j+1)=3*(2*j)+2 by omega]
  change ((zrun (6*(m+1)+14*(2*j)+23)
      (a false (residueLeft n (push true L))
        (P (qpPower (m+1) (alternating 1 (alternating (6*j+1) zeroSide)))))).bind _) = _
  rw [E]
  change ((zrun (6*(m+1)+14*(2*j)+23)
      (a false (residueLeft n (push true L)) (rightRun (m+1) (3*(2*j)+2) zeroSide))).bind _) = _
  rw [firstBirthTransfer,Option.bind_some,pushFalseZero,zrunAdd,oddReturnErasesBirth,
    Option.bind_some,show qpPower (m+1) (P (alternating 3 (tailBlocks j zeroSide))) =
      Q (P (qpPower m (P (alternating 3 (tailBlocks j zeroSide))))) from rfl,
    fatalChainFramed]

#print axioms separatedTripleStops
#print axioms separatedDoubleBirthStops
end BB6.F368.BirthRepair
