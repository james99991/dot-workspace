import F368SeparatorResidue

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BB6.F368.PhaseOrigin

open BB6.F368.TwoSweep
open BB6.F368.ThinGate (P Q thin pairPre)
open BB6.F368.TailPhase (alternatingAdd qpPower)
open BB6.F368.HomogeneousSeam (wideBootEOF leftEnd iter)
open BB6.F368.DigitGrammar (pairOnes)
open BB6.F368.SeparatorResidue (peelTriples ones)

def witnessR : Side :=
  pre [true,false,true,false,true,false,true,true,true,false,true,false,true,false,true] zeroSide
def fixed : Side := pre [true,false,true,false,true,false,true,false,true,false] zeroSide
private theorem zPush : push false zeroSide=zeroSide := by
  funext n; cases n <;> rfl

/-- The extra three aligned left pairs are freshly deposited. The
first wide return does not read the previous left tail. -/
theorem witnessSpawn (L : Side) :
    zrun 31 (a false L witnessR) =
       some (a false (push true (alternating 3 L)) (P (qpPower 1 zeroSide))) := by
  have H : zrun 31 (a false L witnessR) =
       some (a false (push true (alternating 3 L)) (P (qpPower 1 (push false zeroSide)))) := rfl
  rwa [zPush] at H

theorem commonSeam (L : Side) :
    zrun 53 (a false (push true L) (P (qpPower 1 zeroSide))) =
      some (d0 (alternating 1 L) fixed) := by
  change zrun (BB6.F368.HomogeneousSeam.wideClock false (0+1)+33)
    (a false (push true L) (P (qpPower (0+1) zeroSide)))=_
  rw [zrunAdd,wideBootEOF,Option.bind_some]
  rfl

private theorem leftPair0 (R : Side) :
    zrun 3 (d0 zeroSide R)=some (a false zeroSide (P R)) := by
  have E : pre [false,false,false] zeroSide=zeroSide := by
    change push false (push false (push false zeroSide))=zeroSide
    simp only [zPush]
  have H := left00 false zeroSide R
  rw [E] at H
  exact H

theorem commonLedger (n : Nat) :
    zrun 84 (a false (alternating n zeroSide) witnessR) =
      some (d0 (alternating (n+4) zeroSide) fixed) := by
  change zrun (31+53) _=_
  rw [zrunAdd,witnessSpawn,Option.bind_some,commonSeam,←alternatingAdd,←alternatingAdd]
  rw [show 1+3+n=n+4 by omega]

theorem d0Triples (j : Nat) (L R : Side) :
    zrun (8*j) (d0 (alternating (3*j) L) R) = some (d0 L (qpPower j R)) := by
  simpa only [ones,pairOnes] using peelTriples j L R

private theorem spendOne (R : Side) :
    zrun 25 (d0 (alternating 1 zeroSide) R) =
      some (a false zeroSide (P (qpPower 1 (alternating 1 R)))) := by
  have E : alternating 1 zeroSide=pre [false,true,false] zeroSide := by
    change pre [false,true] zeroSide=pre [false,true] (push false zeroSide)
    rw [zPush]
  rw [E,show 25=(3+3)+19 by rfl,zrunAdd,zrunAdd,left010,Option.bind_some,leftPair0,Option.bind_some]
  exact BB6.F368.TailPhase.thinEmptyWide (push true R)

private theorem spendTwo (R : Side) :
    zrun 13 (d0 (alternating 2 zeroSide) R) =
      some (a false zeroSide (P (qpPower 1 R))) := by
  have E : alternating 2 zeroSide=pre [false,true,false] (pre [true,false,false] zeroSide) := by
    change pre [false,true,false,true] zeroSide=pre [false,true,false,true] (push false (push false zeroSide))
    simp only [zPush]
  rw [E,show 13=(3+7)+3 by rfl,zrunAdd,zrunAdd,left010,Option.bind_some]
  have H := left10 false zeroSide (P R)
  change zrun 7 (d0 (pre [true,false,false] zeroSide) (pre [true,false,true] R))=_ at H
  rw [H,Option.bind_some,leftPair0]
  rfl

/-- Prepared family: the short paired-return condition fails for every
index in this ray, yet a second exact return empties the left.
Its inherited right now has A tokens before additional K groups, so
the narrow separator-entry language fails as well. -/
theorem phaseZero (j : Nat) :
    zrun (8*j+117) (a false (alternating (3*j) zeroSide) witnessR) =
      some (a false zeroSide (P (qpPower 1 (alternating 1 (qpPower (j+1) fixed))))) := by
  rw [show 8*j+117=(84+8*(j+1))+25 by omega,zrunAdd,zrunAdd,commonLedger,Option.bind_some,
    show 3*j+4=3*(j+1)+1 by omega,alternatingAdd,d0Triples,Option.bind_some,spendOne]

theorem phaseOne (j : Nat) :
    zrun (8*j+105) (a false (alternating (3*j+1) zeroSide) witnessR) =
      some (a false zeroSide (P (qpPower (j+2) fixed))) := by
  rw [show 8*j+105=(84+8*(j+1))+13 by omega,zrunAdd,zrunAdd,commonLedger,Option.bind_some,
    show 3*j+1+4=3*(j+1)+2 by omega,alternatingAdd,d0Triples,Option.bind_some,spendTwo]
  rfl

theorem phaseTwo (j : Nat) :
    zrun (8*j+103) (a false (alternating (3*j+2) zeroSide) witnessR) =
      some (a false zeroSide (P (qpPower (j+2) fixed))) := by
  rw [show 8*j+103=(84+8*(j+2))+3 by omega,zrunAdd,zrunAdd,commonLedger,Option.bind_some,
    show 3*j+2+4=3*(j+2) by omega,d0Triples,Option.bind_some,leftPair0]

open BB6.F368.RightLanguage (blockBits blockData firstPAdaptor)
open BB6.F368.TailPhase (aw hDigits hAppend blockBank)
open BB6.F368.HomogeneousSeam (exactRight blockLength)
open BB6.F368.WideGate (pairPreAppend pairDigits)
open BB6.F368.SeparatorResidue (run101 hK peelDoubles tallStamp)
open BB6.F368.DigitGrammar (mixedBlock)

def mixedTok (n : Nat) : List Bool := [false,true,false]++aw n
def mixedR (n : Nat) (R : Side) := P (pre (blockBits (mixedTok n)) (P R))

theorem mixedShape (n : Nat) (R : Side) :
    mixedR n R=P (qpPower 1 (alternating 1 (qpPower n (P R)))) := by
  have E : blockBits (mixedTok n) = blockBits [false,true,false] ++ blockBits (aw n) :=
    List.flatMap_append
  have F := BB6.F368.TailPhase.awBits n [] (P R)
  rw [List.append_nil] at F
  change pre (blockBits (aw n)) (P R)=qpPower n (P R) at F
  rw [mixedR,E,preAppend,F]
  rfl

theorem mixedData (n : Nat) : (blockData (mixedTok n)).length=3*n+4 := by
  have E : blockData (mixedTok n) = blockData [false,true,false] ++ blockData (aw n) :=
    List.flatMap_append
  rw [E,List.length_append,blockLength]
  change 4+3*n=3*n+4
  omega

theorem mixedBoot (n : Nat) (L R : Side) :
    zrun (6*n+14) (a false L (mixedR n R)) =
       some (d0 (pairPre (run101 n++[true,true,false,true,true,true]) L) (alternating 1 R)) := by
  rw [mixedR,firstPAdaptor]
  have C : 6*n+14=2*((false::blockData (mixedTok n)).length+1)+2 := by
    change 6*n+14=2*((blockData (mixedTok n)).length+1+1)+2
    rw [mixedData]; omega
  rw [C]
  have H := exactRight false true (false::blockData (mixedTok n)) L (push true R)
  change zrun (2*((false::blockData (mixedTok n)).length+1)+2)
    (a false L (pre (rightWords (false::(blockData (mixedTok n)++[true]))) (pre [false,true] R))) = _ at H
  rw [List.cons_append,blockBank] at H
  have D : hDigits (mixedTok n)++[true,true] = run101 n++[true,true,false,true,true,true] := by
    unfold mixedTok
    rw [hAppend,hK,List.append_assoc]
    rfl
  rw [D] at H
  exact H

theorem mixedEvenCut (m : Nat) (L R : Side) :
    zrun (56*m+32) (a false L (mixedR (2*m) R)) =
      some (d0 L (qpPower 2 (iter tallStamp m (alternating 1 R)))) := by
  rw [show 56*m+32=(6*(2*m)+14+44*m)+18 by omega,zrunAdd,zrunAdd,mixedBoot,Option.bind_some,
    pairPreAppend,peelDoubles,Option.bind_some]
  rfl

theorem mixedOddCut (m : Nat) (L R : Side) :
    zrun (56*m+76) (a false L (mixedR (2*m+1) R)) =
      some (d0 (alternating 2 L)
        (Q (P (alternating 4 (iter tallStamp m (alternating 1 R)))))) := by
  have E : run101 (2*m+1)++[true,true,false,true,true,true] =
      run101 (2*m)++(BB6.F368.DigitGrammar.mixedDigits 2++[true,true]) := by
    have H : run101 (2*m+1)=run101 (2*m)++[true,false,true] :=
      (BB6.F368.SeparatorResidue.run101Comm (2*m)).symm
    rw [H,List.append_assoc]
    rfl
  rw [show 56*m+76=(6*(2*m+1)+14+44*m)+(32+12*2) by omega,zrunAdd,zrunAdd,mixedBoot,Option.bind_some,
    E,pairPreAppend,peelDoubles,Option.bind_some,pairPreAppend,mixedBlock]
  rfl

/-- Absorb the mixed-separator family produced by phaseZero. These
are exact whole returns for empty left, not assumptions that the
machine only visits this right shape. -/
theorem mixedEvenEmpty (m : Nat) (R : Side) :
    zrun (56*m+35) (a false zeroSide (mixedR (2*m) R)) =
      some (a false zeroSide (P (qpPower 2 (iter tallStamp m (alternating 1 R))))) := by
  rw [show 56*m+35=(56*m+32)+3 by omega,zrunAdd,mixedEvenCut,Option.bind_some,leftPair0]

theorem mixedOddEmpty (m : Nat) (R : Side) :
    zrun (56*m+89) (a false zeroSide (mixedR (2*m+1) R)) =
      some (a false zeroSide (P (qpPower 2 (alternating 4 (iter tallStamp m (alternating 1 R)))))) := by
  rw [show 56*m+89=(56*m+76)+13 by omega,zrunAdd,mixedOddCut,Option.bind_some,spendTwo]
  rfl

#print axioms mixedBoot
#print axioms mixedEvenEmpty
#print axioms mixedOddEmpty

#print axioms witnessSpawn
#print axioms commonLedger
#print axioms phaseZero
#print axioms phaseOne
#print axioms phaseTwo
end BB6.F368.PhaseOrigin
