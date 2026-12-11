import F368PhaseOrigin

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BB6.F368.LatentHalt

open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q thin pairPre)
open BB6.F368.RightLanguage (blockBits blockData noPAdaptor)
open BB6.F368.TailPhase (aw hDigits awBits hAppend AsBits blockBank alternatingAdd qpPower)
open BB6.F368.WideGate (pairPreAppend pairDigits)
open BB6.F368.HomogeneousSeam (exactRight blockLength)
open BB6.F368.SeparatorResidue (bankDigits bankPlus run110 onesAdd residueOne peelTriples powAppend hK)
open BB6.F368.DigitGrammar (thinA)

def prefL (U : Side) := pre [true,false,false,false,true,false,false,false,true,false,false,false,true] U
def marked (U : Side) := pre [true,false,true,false,true,true] U

/-- The 44-move finite connector forms the first wide entry without
reading either inherited tail. -/
theorem firstWide (U R : Side) :
    zrun 44 (a true (prefL U) (thinA R)) =
       some (a false (push true U) (P (qpPower 1 (alternating 2 (P (alternating 1 R)))))) := rfl

theorem expose11 (U R : Side) :
    zrun 71 (a true (prefL U) (thinA R)) =
       some (a false (marked U) (P (qpPower 1 (alternating 2 R)))) := by
  rw [show 71=44+27 by rfl,zrunAdd,firstWide,Option.bind_some]
  rfl

private theorem zPush : push false zeroSide=zeroSide := by
  funext n; cases n <;> rfl

def eofInput (n r : Nat) (R : Side) := P (qpPower n (alternating r R))

theorem eofBank (n r : Nat) (L : Side) :
    zrun (6*n+2*r+8) (a false L (eofInput n r zeroSide)) =
       some (d0 (pairPre (bankDigits n r) L) zeroSide) := by
  have B := awBits n (List.replicate r false) zeroSide
  have D := AsBits r [] zeroSide
  rw [List.append_nil] at D
  change pre (blockBits (List.replicate r false)) zeroSide=alternating r zeroSide at D
  rw [D] at B
  unfold eofInput
  rw [←B,noPAdaptor]
  have C : 6*n+2*r+8 = 2*((false::blockData (aw n++List.replicate r false)).length+1)+4 := by
    change 6*n+2*r+8 = 2*(((blockData (aw n++List.replicate r false)).length+1)+1)+4
    have D : blockData (aw n++List.replicate r false) =
       blockData (aw n)++blockData (List.replicate r false) := List.flatMap_append
    rw [D,BB6.F368.DigitGrammar.dataAs,List.length_append,blockLength,List.length_replicate]
    omega
  rw [C]
  have H := exactRight false false (false::blockData (aw n++List.replicate r false)) L zeroSide
  change zrun (2*((false::blockData (aw n++List.replicate r false)).length+1)+4)
    (a false L (pre (rightWords ((false::blockData (aw n++List.replicate r false))++[false])) (push false zeroSide))) = _ at H
  rw [List.cons_append,blockBank,hAppend,BB6.F368.SeparatorResidue.hA,hK,zPush] at H
  exact H

theorem eofDrain (j : Nat) (L : Side) :
    zrun (48+14*j) (a false L (eofInput 1 (3*j+4) zeroSide)) =
       some (d0 L (qpPower (j+3) zeroSide)) := by
  have E : bankDigits 1 (3*j+4)=BB6.F368.SeparatorResidue.ones (3*(j+1))++
      [true,true,false,true,true,true] := by
    rw [bankPlus,show 3*j+4+1=3*(j+1)+2 by omega,onesAdd]
    simp only [List.append_assoc]
    rfl
  rw [show 48+14*j=(6*1+2*(3*j+4)+8)+(8*(j+1)+18) by omega,zrunAdd,eofBank,Option.bind_some,
    E,pairPreAppend,zrunAdd,peelTriples,Option.bind_some]
  have H (R : Side) : zrun 18 (d0 (pre [false,true,false,true,false,false,false,true,false,true,false,true] L) R) =
      some (d0 L (qpPower 2 R)) := rfl
  have G := H (qpPower (j+1) zeroSide)
  rwa [powAppend,show 2+(j+1)=j+3 by omega] at G

theorem markedStop (U R : Side) :
    zrun 8 (d0 (marked U) R)=some (d1 U (P (Q R))) := rfl

theorem latentEofHalt (j : Nat) (U : Side) :
    zrun (127+14*j) (a true (prefL U) (thinA (alternating (3*j+2) zeroSide))) =
       some (d1 U (P (Q (qpPower (j+3) zeroSide)))) := by
  rw [show 127+14*j=(71+(48+14*j))+8 by omega,zrunAdd,zrunAdd,expose11,Option.bind_some,←alternatingAdd]
  have H := eofDrain j (marked U)
  unfold eofInput at H
  rw [show 2+(3*j+2)=3*j+4 by omega,H,Option.bind_some,markedStop]

theorem latentSymbolicHalt (j : Nat) (U R : Side) :
    zrun (125+14*j) (a true (prefL U) (thinA (alternating (3*j+2) (P R)))) =
       some (d1 U (P (Q (qpPower (j+3) (alternating 1 R))))) := by
  rw [show 125+14*j=(71+(46+14*j))+8 by omega,zrunAdd,zrunAdd,expose11,Option.bind_some,←alternatingAdd]
  have H := residueOne 1 (j+1) (marked U) R
  rw [show 16*1+14*(j+1)+16=46+14*j by omega,
      show 3*(j+1)+1=3*j+4 by omega,show 1+(j+1)+1=j+3 by omega] at H
  unfold BB6.F368.SeparatorResidue.sepInput at H
  rw [show 2+(3*j+2)=3*j+4 by omega,H,Option.bind_some,markedStop]

open BB6.F368.DigitGrammar (k enter101 thinAOnes thinAZero mixedDigits prefix101 pairOnes)
open BB6.F368.TailPhase (groupTime thinZeroGroup)

def aShift (R : Side) := pre [true,false] R

theorem aShiftCommuting (n : Nat) (R : Side) :
    push false (BB6.F368.HomogeneousSeam.iter aShift n R) =
      alternating n (push false R) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [BB6.F368.HomogeneousSeam.iter,ih]
    change alternating n (alternating 1 (push false R)) = _
    rw [←alternatingAdd]

theorem thinZeroDigit (b : Bool) (L R : Side) :
    zrun (9+(if b then 5 else 7))
      (a false (pre [false,b] L) (thin R)) =
       some (d0 L (k (push false R))) := by
  exact thinZeroGroup b [] L R

theorem thinOneThenZero (n : Nat) (b : Bool) (L R : Side) :
    zrun ((12*n+12)+(9+(if b then 5 else 7)))
      (a true (alternating n (pre [false,false,false,b] L)) (thin R)) =
       some (d0 L (k (alternating (n+1) (push false R)))) := by
  have E := alternatingReturns n (pre [false,false,false,b] L) R
  rw [←aShiftCommuting] at E
  change zrun (12*n) (a true (alternating n (pre [false,false,false,b] L)) (thin R))=
    some (a true (pre [false,false,false,b] L)
    (thin (BB6.F368.HomogeneousSeam.iter aShift n R))) at E
  rw [zrunAdd,zrunAdd,E,Option.bind_some]
  change ((zrun 12 (a true (pre [false,false] (pre [false,b] L))
    (thin (BB6.F368.HomogeneousSeam.iter aShift n R)))).bind _)=_
  rw [BB6.F368.TailPhase.thinPairPop,Option.bind_some]
  change zrun (9+(if b then 5 else 7)) (a false (pre [false,b] L)
    (thin (aShift (BB6.F368.HomogeneousSeam.iter aShift n R))))=_
  rw [thinZeroDigit]
  change some (d0 L (k (alternating 1
    (push false (BB6.F368.HomogeneousSeam.iter aShift n R)))))=_
  rw [aShiftCommuting]
  rfl

theorem aligned100 (b : Bool) (L R : Side) :
    zrun (if b then 20 else 22) (d0 (pairPre [true,false,false,b] L) R) =
      some (d0 L (k (alternating 1 R))) := by
  cases b <;> rfl

def alignedMixedDigits (n : Nat) (b : Bool) := prefix101 n++[false,b]

theorem alignedMixed (n : Nat) (b : Bool) (L R : Side) :
    zrun (32+12*n+(if b then 0 else 2))
      (d0 (pairPre (alignedMixedDigits n b) L) R) =
      some (d0 L (k (alternating (n+2) R))) := by
  have E : 32+12*n+(if b then 0 else 2)=(6+12*n+12)+(9+(if b then 5 else 7)) := by
    cases b <;> simp <;> omega
  rw [E,zrunAdd,zrunAdd,alignedMixedDigits,pairPreAppend,BB6.F368.DigitGrammar.terminal101,Option.bind_some]
  change ((zrun 12 (a true (pre [false,false] (pre [false,b] L))
    (thinA (alternating n R)))).bind _)=_
  rw [thinAZero,Option.bind_some]
  change zrun (9+(if b then 5 else 7)) (a false (pre [false,b] L)
    (thin (push true (pre [false,true] (alternating n R)))))=_
  rw [thinZeroDigit]
  rfl

def stamps (ds : List Nat) (R : Side) : Side :=
  ds.foldr (fun a S => k (alternating a S)) R

def DReturns (L R : Side) : Prop :=
  ∃ t b U ds, zrun t (d0 L R)=some (a b U (P (stamps ds R)))

theorem stampsAppend (a b : List Nat) (R : Side) :
    stamps (a++b) R=stamps a (stamps b R) := by
  unfold stamps
  rw [List.foldr_append]

theorem dCompose {t : Nat} {L R U : Side} (a : Nat)
    (H : zrun t (d0 L R)=some (d0 U (k (alternating a R))))
    (T : DReturns U (k (alternating a R))) : DReturns L R := by
  obtain ⟨n,b,W,ds,r⟩ := T
  have E := stampsAppend ds [a] R
  change stamps (ds++[a]) R=stamps ds (k (alternating a R)) at E
  refine ⟨t+n,b,W,ds++[a],?_⟩
  rw [zrunAdd,H,Option.bind_some,E,r]

theorem zeroPairs (n : Nat) : pairPre (List.replicate n false) zeroSide=zeroSide := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change push false (push false (pairPre (List.replicate n false) zeroSide))=zeroSide
    rw [ih,zPush,zPush]

theorem padPairs (ds : List Bool) (n : Nat) :
    pairPre (ds++List.replicate n false) zeroSide=pairPre ds zeroSide := by
  rw [pairPreAppend,zeroPairs]

theorem dEmpty (R : Side) : DReturns zeroSide R := by
  have H := BB6.F368.TwoSweep.left00 false zeroSide R
  change zrun 3 (d0 (pairPre [false] (push false zeroSide)) R)=_ at H
  rw [zPush,show pairPre [false] zeroSide=zeroSide from zeroPairs 1] at H
  exact ⟨3,false,zeroSide,[],H⟩

theorem dZeroDigit (ds : List Bool) (R : Side) : DReturns (pairPre (false::ds) zeroSide) R := by
  cases ds with
  | nil =>
    have E : pairPre [false] zeroSide=zeroSide := zeroPairs 1
    rw [E]; exact dEmpty R
  | cons b ds =>
    exact ⟨3,false,push b (pairPre ds zeroSide),[],rfl⟩

private theorem paddedFromEmpty (xs : List Bool) (i a t : Nat) (R : Side)
    (h : zrun t (d0 (pairPre (xs++List.replicate i false) zeroSide) R) =
      some (d0 zeroSide (k (alternating a R)))) : DReturns (pairPre xs zeroSide) R := by
  rw [padPairs] at h
  exact dCompose a h (dEmpty _)

/-- Finite old pair banks always leave D0 at a wide A return. Each
completed block only prepends K A^a, so the first inherited separator
can be carried without changing it or creating one before it. -/
theorem alignedTotal (ds : List Bool) (R : Side) : DReturns (pairPre ds zeroSide) R := by
  match ds with
  | [] => exact dEmpty R
  | false::rest => exact dZeroDigit rest R
  | [true] =>
    exact paddedFromEmpty [true] 3 1 22 R (aligned100 false zeroSide R)
  | [true,false] =>
    exact paddedFromEmpty [true,false] 2 1 22 R (aligned100 false zeroSide R)
  | [true,false,false] =>
    exact paddedFromEmpty [true,false,false] 1 1 22 R (aligned100 false zeroSide R)
  | [true,true] =>
    exact paddedFromEmpty [true,true] 1 0 10 R (threePairs false zeroSide R)
  | true::true::b::t =>
    exact dCompose 0 (threePairs b (pairPre t zeroSide) R) (alignedTotal t _)
  | true::false::false::b::t =>
    exact dCompose 1 (aligned100 b (pairPre t zeroSide) R) (alignedTotal t _)
  | true::false::true::v =>
    rcases BB6.F368.DigitGrammar.initialOnes v with ⟨n,E⟩|⟨n,w,E⟩
    · have H := alignedMixed n false zeroSide R
      change zrun _ (d0 (pairPre (([true,false,true]++List.replicate n true)++[false,false]) zeroSide) R)=_ at H
      rw [←E] at H
      exact paddedFromEmpty (true::false::true::v) 2 (n+2) _ R H
    · cases w with
      | nil =>
        have H := alignedMixed n false zeroSide R
        change zrun _ (d0 (pairPre (([true,false,true]++List.replicate n true)++[false,false]) zeroSide) R)=_ at H
        rw [List.append_assoc] at H
        rw [E]
        exact paddedFromEmpty (true::false::true::(List.replicate n true++[false])) 1 (n+2) _ R (by
          change zrun _ (d0 (pairPre ([true,false,true]++
            ((List.replicate n true++[false])++[false])) zeroSide) R)=_
          rw [List.append_assoc (List.replicate n true)]
          exact H)
      | cons b t =>
        have H := alignedMixed n b (pairPre t zeroSide) R
        rw [←pairPreAppend,alignedMixedDigits,prefix101,List.append_assoc,List.append_assoc] at H
        change zrun _ (d0 (pairPre (true::false::true::(List.replicate n true++false::b::t)) zeroSide) R)=_ at H
        rw [←E] at H
        have lt : t.length < (true::false::true::v).length := by simp [E]; omega
        exact dCompose (n+2) H (alignedTotal t _)
termination_by ds.length

theorem thinAlignedZero (b : Bool) (ds : List Bool) (R : Side) :
    ∃ n x U w, zrun n (a false (pairPre (b::ds) zeroSide) (thin R)) =
       some (a x U (P (stamps (w++[0]) (push false R)))) := by
  obtain ⟨n,x,U,w,E⟩ := alignedTotal ds (k (push false R))
  refine ⟨(9+(if b then 5 else 7))+n,x,U,w,?_⟩
  rw [zrunAdd]
  change ((zrun _ (a false (pre [false,b] (pairPre ds zeroSide)) (thin R))).bind _)=_
  rw [thinZeroDigit,Option.bind_some,E,stampsAppend]
  rfl

theorem thinAlignedOne (ds : List Bool) (R : Side) :
    ∃ n x U w m, zrun n (a true (pairPre ds zeroSide) (thin R)) =
       some (a x U (P (stamps (w++[0]) (alternating (m+1) (push false R))))) := by
  rcases BB6.F368.DigitGrammar.initialOnes ds with ⟨m,E⟩|⟨m,w,E⟩
  · have H := thinOneThenZero m false zeroSide R
    have Z : pre [false,false,false,false] zeroSide=zeroSide := by
      change push false (push false (push false (push false zeroSide)))=zeroSide
      simp only [zPush]
    rw [Z] at H
    change zrun ((12*m+12)+(9+7)) (a true (alternating m zeroSide) (thin R))=_ at H
    rw [E,pairOnes]
    exact ⟨((12*m+12)+(9+7))+3,false,zeroSide,[],m,by
      -- The actual wide exit is one final three-step F0.
      have G := BB6.F368.TwoSweep.left00 false zeroSide (k (alternating (m+1) (push false R)))
      have Z3 : pre [false,false,false] zeroSide=zeroSide := by
        change push false (push false (push false zeroSide))=zeroSide
        simp only [zPush]
      rw [Z3] at G
      rw [zrunAdd,H,Option.bind_some]
      exact G⟩
  · cases w with
    | nil =>
      have H := thinOneThenZero m false zeroSide R
      have Z : pre [false,false,false,false] zeroSide=pre [false,false] zeroSide := by
        change push false (push false (push false (push false zeroSide)))=push false (push false zeroSide)
        simp only [zPush]
      rw [Z] at H
      change zrun ((12*m+12)+(9+7))
        (a true (alternating m (pairPre [false] zeroSide)) (thin R))=_ at H
      rw [E,pairPreAppend,pairOnes]
      exact ⟨((12*m+12)+(9+7))+3,false,zeroSide,[],m,by
        have G := BB6.F368.TwoSweep.left00 false zeroSide (k (alternating (m+1) (push false R)))
        have Z3 : pre [false,false,false] zeroSide=zeroSide := by
          change push false (push false (push false zeroSide))=zeroSide
          simp only [zPush]
        rw [Z3] at G
        rw [zrunAdd,H,Option.bind_some]
        exact G⟩
    | cons b tail =>
      have H := thinOneThenZero m b (pairPre tail zeroSide) R
      obtain ⟨n,x,U,ss,T⟩ := alignedTotal tail (k (alternating (m+1) (push false R)))
      have F := stampsAppend ss [0] (alternating (m+1) (push false R))
      rw [E,pairPreAppend,pairOnes]
      refine ⟨((12*m+12)+(9+(if b then 5 else 7)))+n,x,U,ss,m,?_⟩
      change zrun (((12*m+12)+(9+(if b then 5 else 7)))+n)
        (a true (alternating m (pre [false,false,false,b] (pairPre tail zeroSide))) (thin R))=_
      rw [zrunAdd,H,Option.bind_some,T,F]
      rfl

/-- After a latent separator birth with an aligned old left bank,
the first wide entrance retains the marked P, preceded by at least
one K. This does not claim that the next wide episode is safe. -/
theorem latentFirstWide (x : Bool) (ds : List Bool) (g : Nat) (S : Side) :
    ∃ n y U w m, zrun n (a x (pairPre ds zeroSide) (P (P (qpPower g (P S))))) =
       some (a y U (P (stamps (w++[0]) (alternating (m+1) (qpPower g (P S)))))) := by
  let R := push true (qpPower g (P S))
  cases x with
  | true =>
    obtain ⟨n,y,U,w,m,H⟩ := thinAlignedOne ds R
    refine ⟨n,y,U,w,m+1,?_⟩
    change zrun n (a true (pairPre ds zeroSide) (thin R))=_
    rw [alternatingAdd]
    exact H
  | false =>
    cases ds with
    | nil =>
      rw [show pairPre [] zeroSide=pairPre [false] zeroSide from (zeroPairs 1).symm]
      obtain ⟨n,y,U,w,H⟩ := thinAlignedZero false [] R
      exact ⟨n,y,U,w,0,H⟩
    | cons b t =>
      obtain ⟨n,y,U,w,H⟩ := thinAlignedZero b t R
      exact ⟨n,y,U,w,0,H⟩

theorem stampedBit (w : List Nat) (R : Side) :
    (P (stamps (w++[0]) R)) 5=true := by
  cases w <;> rfl

theorem pureAltBit (j : Nat) (R : Side) :
    (BB6.F368.SeparatorResidue.sepInput 0 (3*j+2) R) 5=false := by
  have E : 3*j+2=2+3*j := by omega
  unfold BB6.F368.SeparatorResidue.sepInput
  rw [E,alternatingAdd]
  rfl

theorem protectedNotDirect (w : List Nat) (T : Side) (j : Nat) (R : Side) :
    P (stamps (w++[0]) T) ≠ BB6.F368.SeparatorResidue.sepInput 0 (3*j+2) R := by
  intro H
  have E := congrFun H 5
  rw [stampedBit,pureAltBit] at E
  cases E

#print axioms protectedNotDirect
#print axioms thinAlignedOne
#print axioms latentFirstWide
#print axioms alignedTotal
#print axioms thinAlignedZero
#print axioms thinOneThenZero
#print axioms aligned100
#print axioms alignedMixed
theorem latentEofFirstUndefined (j : Nat) (U : Side) :
    zrun ((127+14*j)+1) (a true (prefL U) (thinA (alternating (3*j+2) zeroSide)))=none := by
  rw [zrunAdd,latentEofHalt,Option.bind_some]
  rfl

theorem latentSymbolicFirstUndefined (j : Nat) (U R : Side) :
    zrun ((125+14*j)+1) (a true (prefL U) (thinA (alternating (3*j+2) (P R))))=none := by
  rw [zrunAdd,latentSymbolicHalt,Option.bind_some]
  rfl

#print axioms latentEofFirstUndefined
#print axioms latentSymbolicFirstUndefined
#print axioms firstWide
#print axioms expose11
#print axioms latentEofHalt
#print axioms latentSymbolicHalt
end BB6.F368.LatentHalt
