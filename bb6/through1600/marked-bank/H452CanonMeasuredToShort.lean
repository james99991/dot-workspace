import H452CanonMeasuredFrame
import H452CanonTailTwoFailures
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem h452CanonicalResultRightLength (X : H452Normalize33Tape) (W : List Nat) :
    (h452Normalize33Result X W).R.length = X.R.length + W.length := by
  induction W generalizing X with
  | nil => simp [h452Normalize33Result]
  | cons h W ih =>
    change (h452Normalize33Result (h452Normalize33Advance X h) W).R.length = _
    rw [ih]
    simp only [h452Normalize33Advance,List.length_cons,clockSweep_length]
    omega

private theorem canonPaidWeak (q a b c d : Nat) (W : List Nat)
    (H : h452Normalize33LeftPaidTo q a b c d W) : h452Normalize33LeftPaid a b c d W := by
  induction W generalizing a b c d with
  | nil => exact True.intro
  | cons h W ih =>
    rcases H with ⟨A,B,C,D,E⟩
    exact ⟨A,B,C,by omega,ih _ _ _ _ E⟩

/-- A paid canonical transfer with the measured small suffix passes
both subsequent recovery connectors without a separate right-vector
comparison. This theorem uses only the input ledger and measured suffix. -/
theorem h452CanonMeasuredThroughShort {n : Nat} (X : H452Normalize33Tape) (W : List Nat)
    (NX : X.R≠[])
    (B : ClockBudget (h452Normalize33Reserve (W++fifthMeasuredSuffix).length +
        251*4^(W++fifthMeasuredSuffix).length) ((2*X.p+13)::X.R))
    (P : h452Normalize33LeftPaidTo 251 X.a X.b X.c X.d (W++fifthMeasuredSuffix))
    (H : MacroAt n (h452Normalize33Frame X (W++fifthMeasuredSuffix) [(.O,1)])) :
    let V := W++fifthMeasuredSuffix
    let Y := h452Normalize33Result X V
    ∃ t, t+V.length+72*4^X.R.length=72*4^(X.R.length+V.length) ∧
      MacroAt (n+t+(3960*4^(X.R.length+V.length)-13))
        ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,418867623)::(.O,1)::(.W,9370833349)::(.O,1)::(.W,16821225395)::(.O,1)::(.W,165993788351)::(.O,1)::(.W,7061925193)::(.O,1)::(.W,88361992813)::(.O,1)::(.W,593950889725)::(.O,1)::(.W,3337860983101)::(.O,1)::(.W,17199719379517)::corePack (clockSweep 3604480 (Y.R.drop 6))⟩ := by
  intro V Y
  obtain ⟨G,NY,Pay⟩ := h452Normalize33GuardsAndEndBudget 251 X V NX B P
  obtain ⟨t,Clock,Out⟩ := bH452NormalizeTallShortSweep X V [(.O,1)] G H
  have LR : h452Normalize33LeftPaid X.a X.b X.c X.d V := canonPaidWeak 251 _ _ _ _ V P
  rw [h452CanonMeasuredExit X W NX LR] at Out
  have YL : Y.R.length=X.R.length+V.length := h452CanonicalResultRightLength X V
  have YG : 6<Y.R.length := by
    rw [YL]
    have J : fifthMeasuredSuffix.length=11 := by decide
    simp only [V,List.length_append,J]
    omega
  have Tail := h452CanonMeasuredTailPaid251 Y.R Pay YG
  have Mid : MacroAt (n+t)
     ⟨.mBR,[(.O,2),(.W,9370833404),(.Z,0),(.W,418867637),(.O,0),
         (.W,7149324),(.Z,1),(.W,1),(.O,1)],
         oddRelayFeed (fifthMeasuredRightHead++Y.R.drop 6)⟩ := Out
  have Done := h452CanonicalThroughTwoFailures (Y.R.drop 6) Tail (by
    simpa only [oddRelayFeed,fifthMeasuredRightHead,corePack,List.cons_append,List.nil_append] using Mid)
  have E : (Y.R.drop 6).length+6 = X.R.length+V.length := by
    rw [List.length_drop,YL]
    omega
  rw [E] at Done
  exact ⟨t,Clock,Done⟩

#print axioms h452CanonMeasuredThroughShort
end BB6.H452
