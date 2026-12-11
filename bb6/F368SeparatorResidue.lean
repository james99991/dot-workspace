import F368SeparatorReset

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BB6.F368.SeparatorResidue

open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q thin pairPre)
open BB6.F368.RightLanguage (blockBits blockData firstPAdaptor)
open BB6.F368.TailPhase (aw awBits hDigits hAppend qpPower blockBank AsBits)
open BB6.F368.WideGate (pairDigits pairPreAppend)
open BB6.F368.HomogeneousSeam (exactRight blockLength iter)
open BB6.F368.DigitGrammar (k thinA Block word clock output grammarExact grammarEarly grammarLone
  terminal101 mixedBlock tripleWords tripleClocks)

def ones (r : Nat) := List.replicate r true
def run101 : Nat → List Bool
  | 0 => []
  | n+1 => [true,false,true]++run101 n
def run110 : Nat → List Bool
  | 0 => []
  | n+1 => [true,true,false]++run110 n

theorem hA (r : Nat) : hDigits (List.replicate r false)=ones r := by
  unfold hDigits ones
  rw [BB6.F368.DigitGrammar.dataAs]
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ,List.reverse_cons,List.map_append,ih]
    exact List.replicate_succ'.symm

theorem run101Comm (n : Nat) :
    run101 n++[true,false,true]=[true,false,true]++run101 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ([true,false,true]++run101 n)++[true,false,true] = _
    rw [List.append_assoc,ih]
    rfl

theorem hK (n : Nat) : hDigits (aw n)=run101 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change hDigits ([false,true]++aw n) = _
    rw [hAppend,ih]
    exact run101Comm n

def sepInput (n r : Nat) (R : Side) := P (qpPower n (alternating r (P R)))
def bankDigits (n r : Nat) := ones r++run101 n++[true,true]

theorem separatorScan (n r : Nat) (L R : Side) :
    zrun (6*n+2*r+6) (a false L (sepInput n r R)) =
       some (d0 (pairPre (bankDigits n r) L) (alternating 1 R)) := by
  have B := awBits n (List.replicate r false) (P R)
  have D := AsBits r [] (P R)
  rw [List.append_nil] at D
  change pre (blockBits (List.replicate r false)) (P R)=alternating r (P R) at D
  rw [D] at B
  unfold sepInput
  rw [←B,firstPAdaptor]
  have C : 6*n+2*r+6 = 2*((false::blockData (aw n++List.replicate r false)).length+1)+2 := by
    change 6*n+2*r+6 = 2*(((blockData (aw n++List.replicate r false)).length+1)+1)+2
    have D : blockData (aw n++List.replicate r false) =
       blockData (aw n)++blockData (List.replicate r false) := List.flatMap_append
    rw [D,BB6.F368.DigitGrammar.dataAs,List.length_append,blockLength,List.length_replicate]
    omega
  rw [C]
  have H := exactRight false true (false::blockData (aw n++List.replicate r false)) L (push true R)
  change zrun (2*((false::blockData (aw n++List.replicate r false)).length+1)+2)
    (a false L (pre (rightWords (false::(blockData (aw n++List.replicate r false)++[true]))) (pre [false,true] R))) = _ at H
  rw [List.cons_append,blockBank,hAppend,hA,hK] at H
  rw [bankDigits]
  exact H

theorem run110Eq (n : Nat) :
    true::(run101 n++[true,true])=run110 n++[true,true,true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::(([true,false,true]++run101 n)++[true,true]) =
      ([true,true,false]++run110 n)++[true,true,true]
    rw [List.append_assoc,List.append_assoc]
    exact congrArg (List.append [true,true,false]) ih

theorem bankPlus (n r : Nat) :
    bankDigits (n+1) r =
      ones (r+1)++[false]++run110 n++[true,true,true] := by
  unfold bankDigits
  change (ones r++([true,false,true]++run101 n))++[true,true] = _
  have E : ones (r+1)=ones r++[true] := List.replicate_succ'
  rw [E]
  simp only [List.append_assoc]
  congr 1
  change [true,false]++(true::(run101 n++[true,true])) = _
  rw [run110Eq]
  rfl

def triples (j : Nat) := List.replicate j (Block.triple true)
def lows (n : Nat) := List.replicate n (Block.triple false)

theorem lowWords (n : Nat) : word (lows n)=run110 n := by
  induction n with
  | zero => rfl
  | succ n ih => change [true,true,false]++word (lows n)=_; rw [ih]; rfl

theorem lowClocks (n : Nat) : clock (lows n)=10*n := by
  induction n with
  | zero => rfl
  | succ n ih => change 10+clock (lows n)=_; rw [ih]; omega

theorem tripleOut (j : Nat) (R : Side) : output (triples j) R=qpPower j R := by
  induction j generalizing R with
  | zero => rfl
  | succ j ih =>
    change output (triples j) (Q (P R))=_
    rw [ih,BB6.F368.TailPhase.qpShift]

theorem lowOut (n : Nat) (R : Side) : output (lows n) R=qpPower n R := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    change output (lows n) (Q (P R))=_
    rw [ih,BB6.F368.TailPhase.qpShift]

theorem peelTriples (j : Nat) (L R : Side) :
    zrun (8*j) (d0 (pairPre (ones (3*j)) L) R) = some (d0 L (qpPower j R)) := by
  have H := grammarExact (triples j) L R
  have E : word (triples j)=ones (3*j) := tripleWords j
  have C : clock (triples j)=8*j := tripleClocks j
  rwa [E,C,tripleOut] at H

theorem peelLows (n : Nat) (L R : Side) :
    zrun (10*n) (d0 (pairPre (run110 n) L) R) = some (d0 L (qpPower n R)) := by
  have H := grammarExact (lows n) L R
  rwa [lowWords,lowClocks,lowOut] at H

theorem powAppend (m n : Nat) (R : Side) :
    qpPower m (qpPower n R)=qpPower (m+n) R := by
  induction m with
  | zero => simp [qpPower]
  | succ m ih => rw [Nat.succ_add,qpPower,qpPower,ih]

theorem onesAdd (a b : Nat) : ones (a+b)=ones a++ones b := by
  induction a with
  | zero => simp [ones]
  | succ a ih =>
    rw [Nat.succ_add]
    change true::ones (a+b)=true::(ones a++ones b)
    rw [ih]

theorem peelAt (n r j : Nat) (ds : List Bool) (L R : Side)
    (E : bankDigits n r=ones (3*j)++ds) :
    zrun (6*n+2*r+6+8*j) (a false L (sepInput n r R)) =
      some (d0 (pairPre ds L) (qpPower j (alternating 1 R))) := by
  rw [zrunAdd,separatorScan,Option.bind_some,E,pairPreAppend,peelTriples]

theorem bankZero (r : Nat) : bankDigits 0 r=ones (r+2) := by
  unfold bankDigits
  rw [onesAdd]
  simp [run101]
  rfl

theorem residueTwoZero (j : Nat) (L R : Side) :
    zrun (14*j+18) (a false L (sepInput 0 (3*j+2) R)) =
       some (d0 (pairPre [true] L) (qpPower (j+1) (alternating 1 R))) := by
  have E : bankDigits 0 (3*j+2)=ones (3*(j+1))++[true] := by
    rw [bankZero,show 3*j+2+2=3*(j+1)+1 by omega,onesAdd]
    rfl
  simpa only [show 6*0+2*(3*j+2)+6+8*(j+1)=14*j+18 by omega]
    using peelAt 0 (3*j+2) (j+1) [true] L R E

theorem residueTwoPrepared (j : Nat) (L R : Side) :
    zrun (14*j+21) (a false (push true L) (sepInput 0 (3*j+2) R)) =
       some (d1 L (P (qpPower (j+1) (alternating 1 R)))) := by
  rw [show 14*j+21=(14*j+18)+3 by omega,zrunAdd,residueTwoZero,Option.bind_some]
  rfl

theorem residueTwoPlus (n j : Nat) (L R : Side) :
    zrun (6*(n+1)+14*j+21) (a false L (sepInput (n+1) (3*j+2) R)) =
       some (a false (push true (pairPre ((run110 n++[true,true,true]).drop 1) L))
         (P (qpPower (j+1) (alternating 1 R)))) := by
  have X : run110 n++[true,true,true]=true::(run110 n++[true,true,true]).drop 1 := by cases n <;> rfl
  have E : bankDigits (n+1) (3*j+2)=
      ones (3*(j+1))++(false::true::(run110 n++[true,true,true]).drop 1) := by
    rw [bankPlus,show 3*j+2+1=3*(j+1) by omega]
    simp only [List.append_assoc]
    exact congrArg (fun w => ones (3*(j+1))++(false::w)) X
  rw [show 6*(n+1)+14*j+21=(6*(n+1)+2*(3*j+2)+6+8*(j+1))+3 by omega,
    zrunAdd,peelAt _ _ _ _ _ _ E,Option.bind_some]
  rfl

theorem residueOne (n j : Nat) (L R : Side) :
    zrun (16*n+14*j+16) (a false L (sepInput n (3*j+1) R)) =
       some (d0 L (qpPower (n+j+1) (alternating 1 R))) := by
  cases n with
  | zero =>
    have E : bankDigits 0 (3*j+1) = ones (3*(j+1))++[] := by
      rw [bankZero,List.append_nil]; congr 1
    simpa only [show 6*0+2*(3*j+1)+6+8*(j+1)=16*0+14*j+16 by omega,Nat.zero_add,BB6.F368.ThinGate.pairPre,List.foldr_nil]
      using peelAt 0 (3*j+1) (j+1) [] L R E
  | succ n =>
    have E : bankDigits (n+1) (3*j+1) = ones (3*j)++(run110 (n+1)++[true,true,true]) := by
      rw [bankPlus,show 3*j+1+1=3*j+2 by omega,onesAdd]
      simp only [List.append_assoc]
      rfl
    rw [show 16*(n+1)+14*j+16 = ((6*(n+1)+2*(3*j+1)+6+8*j)+10*(n+1))+8 by omega,
      zrunAdd,zrunAdd,peelAt _ _ _ _ _ _ E,Option.bind_some,pairPreAppend,peelLows,
      Option.bind_some,powAppend]
    have T := threePairs true L (qpPower (n+1+j) (alternating 1 R))
    exact T

def tallStamp (R : Side) := Q (P (alternating 3 R))
def doubles (m : Nat) := List.replicate m (Block.mixed 1)

theorem doubleWords (m : Nat) : word (doubles m)=run101 (2*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change [true,false,true,true,false,true]++word (doubles m)=_
    rw [show 2*(m+1)=((2*m)+1)+1 by omega,ih]
    rfl

theorem doubleClocks (m : Nat) : clock (doubles m)=44*m := by
  induction m with
  | zero => rfl
  | succ m ih => change 44+clock (doubles m)=_; rw [ih]; omega

theorem doubleOut (m : Nat) (R : Side) : output (doubles m) R=iter tallStamp m R := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih => exact ih (tallStamp R)

theorem peelDoubles (m : Nat) (L R : Side) :
    zrun (44*m) (d0 (pairPre (run101 (2*m)) L) R) =
      some (d0 L (iter tallStamp m R)) := by
  have H := grammarExact (doubles m) L R
  rwa [doubleWords,doubleClocks,doubleOut] at H

theorem residueZeroEven (m j : Nat) (L R : Side) :
    zrun (56*m+14*j+6) (a false L (sepInput (2*m) (3*j) R)) =
       some (d0 (pairPre [true,true] L) (iter tallStamp m (qpPower j (alternating 1 R)))) := by
  have E : bankDigits (2*m) (3*j)=ones (3*j)++(run101 (2*m)++[true,true]) := by simp [bankDigits,List.append_assoc]
  rw [show 56*m+14*j+6=(6*(2*m)+2*(3*j)+6+8*j)+44*m by omega,
    zrunAdd,peelAt _ _ _ _ _ _ E,Option.bind_some,pairPreAppend,peelDoubles]

theorem residueZeroOdd (m j : Nat) (L R : Side) :
    zrun (56*m+14*j+42) (a false L (sepInput (2*m+1) (3*j) R)) =
       some (a true L (thinA (alternating 2 (iter tallStamp m (qpPower j (alternating 1 R)))))) := by
  have C : run101 (2*m+1)=run101 (2*m)++[true,false,true] := (run101Comm (2*m)).symm
  have E : bankDigits (2*m+1) (3*j)=ones (3*j)++(run101 (2*m)++BB6.F368.DigitGrammar.prefix101 2) := by
    rw [bankDigits,C]; simp only [List.append_assoc]; rfl
  rw [show 56*m+14*j+42=((6*(2*m+1)+2*(3*j)+6+8*j)+44*m)+(6+12*2) by omega,
    zrunAdd,zrunAdd,peelAt _ _ _ _ _ _ E,Option.bind_some,pairPreAppend,peelDoubles,
    Option.bind_some,terminal101]

def guard9 (L : Side) : Side := pre ([true,false,true,false,true]++List.replicate 9 false) L
def restored (L : Side) : Side := pre [true,false,true,false,true] L

/-- Nine explicit zeros suffice; the older left is preserved verbatim. -/
theorem nineGuard (L R : Side) :
    zrun 57 (d0 (guard9 L) (alternating 1 R)) =
       some (a false (restored L) (P (qpPower 1 (alternating 1 R)))) := rfl

theorem nineGuardSource (b : Bool) (gs : List Bool) (L R : Side) :
    zrun (BB6.F368.TailPhase.groupTime b gs+57)
      (a false (pre [false,b] (bank gs (guard9 L))) (thin R)) =
       some (a false (restored L) (P (qpPower (gs.length+2) (push false R)))) := by
  rw [zrunAdd,BB6.F368.TailPhase.thinZeroGroup,Option.bind_some]
  exact nineGuard L (push true (P (qpPower gs.length (push false R))))

def eightExample : Zip :=
  d0 (pre ([true,false,true,false,true]++List.replicate 8 false++[true]) zeroSide)
    (Q (P zeroSide))

theorem eightFails :
    ∃ c d, zrun 30 eightExample=some c ∧ c.bit=true ∧
      zrun 57 eightExample=some d ∧ d.l 0=true ∧ d.l 4=false := by
  exact ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩

theorem thinA1Lead (gs : List Bool) (L U R : Side)
    (E : pre [false,true] U=bank gs L) :
    zrun (9+dropClock gs) (a true (push true U) (thin R)) =
       some (d0 L (qpPower gs.length (P (push false R)))) := by
  rw [zrunAdd,BB6.F368.ThinGate.enter,Option.bind_some]
  change zrun (dropClock gs) (d0 (pre [false,true] U) (P (push false R)))=_
  rw [E,manyThreePairs,BB6.F368.TailPhase.dropsQP]

/-- At least one complete group is needed for this wide separator
birth. The first pair of the first group is virtual. -/
theorem thinA1WideSeparator (b : Bool) (gs : List Bool) (c : Bool) (U R : Side) :
    zrun ((9+dropClock (b::gs))+3)
      (a true (pre [true,false,true,false,b] (bank gs (pre [false,false,false,c] U))) (thin R)) =
       some (a false (push c U) (P (qpPower (gs.length+1) (P (push false R))))) := by
  rw [zrunAdd]
  change (zrun (9+dropClock (b::gs)) (a true
    (push true (pre [false,true,false,b] (bank gs (pre [false,false,false,c] U)))) (thin R))).bind _=_
  have H := thinA1Lead (b::gs) (pre [false,false,false,c] U)
    (pre [false,true,false,b] (bank gs (pre [false,false,false,c] U))) R rfl
  rw [H,Option.bind_some]
  rfl

/-- The measured wide-birth shape with a leader over an aligned old
tail safely erases its 11. No constraint on the farther right tape,
apart from the already established right language, is necessary. -/
theorem thinA1WideErasure (b : Bool) (gs bs : List Bool) (R : Side)
    (valid : BB6.F368.RightLanguage.Lang
      (P (qpPower (gs.length+1) (P (push false R))))) :
    ∃ k c, zrun (((9+dropClock (b::gs))+3)+k)
      (a true (pre [true,false,true,false,b]
         (bank gs (pre [false,false,false,true] (pairPre bs zeroSide)))) (thin R)) =
       some c ∧ BB6.F368.ThinGate.Leaves c ∧ ¬ BB6.F368.LeftProvenance.Has11 c.l := by
  obtain ⟨k,c,E,lv,h⟩ := BB6.F368.TailPhase.alwaysBreakP (gs.length+1) bs (push false R) valid
  refine ⟨k,c,?_,lv,h⟩
  rw [zrunAdd,thinA1WideSeparator,Option.bind_some]
  exact E

/-- After any complete groups, the extra separator can also be created
at a thin return. Classifying observed wide births is not closure. -/
theorem thinA1LatentSeparator (gs : List Bool) (b : Bool) (U V R : Side)
    (E : pre [false,true] V=bank gs (pre [false,true,false,false,false,b] U)) :
    zrun ((9+dropClock gs)+6) (a true (push true V) (thin R)) =
       some (a b U (P (P (qpPower gs.length (P (push false R)))))) := by
  rw [zrunAdd,thinA1Lead gs _ _ _ E,Option.bind_some]
  rfl

theorem latentPrepared :
    zrun 15 (a true (push true zeroSide) (thinA zeroSide)) =
       some (a false zeroSide (P (P (P (alternating 1 zeroSide))))) := by
  have E : push false zeroSide=zeroSide := by funext n; cases n <;> rfl
  have H : pre [false,true] zeroSide = bank [] (pre [false,true,false,false,false,false] zeroSide) := by
    change push false (push true zeroSide)=push false (push true (push false (push false (push false (push false zeroSide)))))
    simp only [E]
  exact thinA1LatentSeparator [] false zeroSide zeroSide (push true zeroSide) H

#print axioms nineGuard
#print axioms nineGuardSource
#print axioms eightFails
#print axioms thinA1WideSeparator
#print axioms thinA1WideErasure
#print axioms thinA1LatentSeparator
#print axioms latentPrepared

#print axioms separatorScan
#print axioms residueZeroEven
#print axioms residueZeroOdd
#print axioms residueOne
#print axioms residueTwoPlus
#print axioms residueTwoPrepared
end BB6.F368.SeparatorResidue
