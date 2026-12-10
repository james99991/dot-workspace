import H452CanonEntryJoin
import H452ContextRoot5008
import H452CanonMeasuredToShort
import H452CanonSuffixEval
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def WXcut (e : Nat → Nat) :=
  first11 ++ (((List.range' 10 1119).map
    (fun i => (rootedWidth i-1,seedNames i))).reverse.map (canonicalRail e))

theorem WXS (e : Nat → Nat) : WX e=WXcut e++fifthMeasuredSuffix := by
  have E : List.range' 0 1129 = List.range' 0 10 ++ List.range' 10 1119 :=
    (List.range'_append_1 (s:=0) (m:=10) (n:=1119)).symm
  have F : (((List.range' 0 10).map (fun i => (rootedWidth i-1,seedNames i))).reverse
      |>.map (canonicalRail e)) ++ [0] = fifthMeasuredSuffix :=
    h452FifthMeasuredRootSuffixEval e
  unfold WX WXcut deepR
  rw [E,List.map_append,List.reverse_append,List.map_append]
  simp only [List.append_assoc]
  rw [F]

theorem leftPays251 (e : Nat → Nat) :
    h452Normalize33LeftPaidTo 251 (RX e).a (RX e).b (RX e).c (RX e).d (WX e) := by
  have E := canonicalLower e deepR
  rw [deepHalf] at E
  have K := railLowerAppend (railLowerAppend (railLowerRefl first11) E) (railLowerRefl [0])
  rw [leftBase] at K
  exact h452Normalize33LeftPaidToMono 251 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    K h452FifthPreparedCanonicalLeft251

theorem rightPays251 (e : Nat → Nat) :
    ClockBudget (h452Normalize33Reserve (WX e).length+251*4^(WX e).length) ((2*(RX e).p+13)::(RX e).R) := by
  have E := canonicalRightOffset e rightValues
  rw [rightBase] at E
  have Q : H452RailEvenOffset ((2*fifthCanonicalBase.p+13)::fifthCanonicalBase.R)
      ((2*(RX e).p+13)::(RX e).R) := .cons (k:=0) E
  rw [WXL,←show fifthCanonicalLeft.length=1141 by decide +kernel]
  exact h452ClockBudgetEvenOffset _ Q h452FifthPreparedCanonicalRight251

theorem blankH452ThroughCanonical42796 :
    ∃ n e t, 10^784≤n ∧ t+1141+72*4^151=72*4^1292 ∧
      MacroAt (n+586666361184331992845312358261900910382822897375789640183208449414061814331840971380818444142+t+(3960*4^1292-13))
        ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,418867623)::(.O,1)::(.W,9370833349)::(.O,1)::(.W,16821225395)::(.O,1)::(.W,165993788351)::(.O,1)::(.W,7061925193)::(.O,1)::(.W,88361992813)::(.O,1)::(.W,593950889725)::(.O,1)::(.W,3337860983101)::(.O,1)::(.W,17199719379517)::corePack (clockSweep 3604480 ((h452Normalize33Result (RX e) (WX e)).R.drop 6))⟩ := by
  obtain ⟨n,e,B,H⟩ := blankH452ThroughContext5008
  change MacroAt (n+586666361184331992845312358261900910382822897375789640183208449414061814331840971380818444142) (interp e (addLeftContext deepC ContextPart5008Done)) at H
  rw [entryShape,WXS] at H
  have N : (RX e).R≠[] := by intro I; have L := RXL e; rw [I] at L; contradiction
  have P := leftPays251 e
  have Q := rightPays251 e
  rw [WXS] at P Q
  obtain ⟨t,T,Out⟩ := h452CanonMeasuredThroughShort (RX e) (WXcut e) N Q P H
  rw [←WXS e,WXL,RXL] at T Out
  exact ⟨n,e,t,B,T,Out⟩

#print axioms blankH452ThroughCanonical42796

end BB6.H452.Symbolic.CanonJoin
