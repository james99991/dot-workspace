import H452NextGapCutReads
import H452NextGapSources
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

/-- At the starter slot r29, the two strip charges cancel the decoder
constant. This is the one low-index payer not supplied by the
grandfathered tall-vector depth. -/
theorem h452GapStartupR29 (a b p x y z u s t : Nat) (U R : List Nat)
    (LU : 366≤U.length) (Len : R.length=364)
    (Full : (h452NormalizeStripResult a b ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=x::y::z::u::R)
    (U0 : 8589934591≤U[348]'(by omega)) :
    let V := (2*s+7)::(2*t+7)::clockSweep 512 R
    let r29 := (V[13]?.getD 0-4294967295)/2
    3074958752*4+1≤2*r29+3709900431-16 := by
  intro V r29
  let S := x::y::z::u::R
  have LL : S.length=368 := by simp [S,Len]
  have H := h452StripLeadRightAffine a b p U S LU LL Full 15 (by decide)
    (by simpa only [show (363:Nat)-15=348 by decide] using Nat.le_trans (by decide : 1≤8589934591) U0)
  have read : V[13]?.getD 0=2*U[348]'(by omega)+3-4294967296 := by
    have I : 13<V.length := by simp [V,clockSweep_length,Len]
    rw [List.getElem?_eq_getElem I,Option.getD_some]
    simp only [V,show (13:Nat)=11+1+1 by decide,List.getElem_cons_succ]
    rw [h452ClockSweepNonlastAt 512 R 11 (by omega)]
    simp only [S,show (15:Nat)=11+1+1+1+1 by decide,List.getElem_cons_succ,
      show (363:Nat)-(11+1+1+1+1)=348 by decide] at H
    rw [H,Nat.sub_sub]
  dsimp only [r29]
  rw [read]
  omega

#print axioms h452GapStartupR29
end BB6.H452
