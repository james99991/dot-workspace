import H452DigitExactIteration
import H452DigitAdvanceBase
import H452DigitAdvancePlusFour
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Exact full prepared exit described by one pass over the entry widths. -/
theorem h452MixedExactBase516 {n : Nat} (L : DigitLeftFrame)
    (H : MacroAt n ⟨.mBR,L.tape,oddRelayFeed mixedPreparedBase⟩) :
    MacroAt (n+mixedElapsedBase)
      ⟨.mBR,(digitLeftRunLinear mixedScheduleBase mixedPreparedBase 0 L).tape,oddRelayFeed (mixedEndingBase)⟩ := by
  have B : ∀ m ∈ mixedScheduleBase, m≤3 := by
    have V : (mixedScheduleBase.all (fun m => decide (m≤3))) = true := by decide +kernel
    intro m H
    exact of_decide_eq_true (List.all_eq_true.mp V m H)
  have N : mixedScheduleBase.length < mixedPreparedBase.length := by decide +kernel
  rw [←mixedElapsedBaseExact,←mixedEndingBaseExact,←h452DigitLeftLinear _ _ _ N]
  exact h452DigitPaidExactIterate mixedScheduleBase L mixedPreparedBase B h452MixedPreparedBase516 H

#print axioms h452MixedExactBase516

/-- Exact full prepared exit described by one pass over the entry widths. -/
theorem h452MixedExactPlusFour516 {n : Nat} (L : DigitLeftFrame)
    (H : MacroAt n ⟨.mBR,L.tape,oddRelayFeed mixedPreparedPlusFour⟩) :
    MacroAt (n+mixedElapsedPlusFour)
      ⟨.mBR,(digitLeftRunLinear mixedSchedulePlusFour mixedPreparedPlusFour 0 L).tape,oddRelayFeed (mixedEndingPlusFour)⟩ := by
  have B : ∀ m ∈ mixedSchedulePlusFour, m≤3 := by
    have V : (mixedSchedulePlusFour.all (fun m => decide (m≤3))) = true := by decide +kernel
    intro m H
    exact of_decide_eq_true (List.all_eq_true.mp V m H)
  have N : mixedSchedulePlusFour.length < mixedPreparedPlusFour.length := by decide +kernel
  rw [←mixedElapsedPlusFourExact,←mixedEndingPlusFourExact,←h452DigitLeftLinear _ _ _ N]
  exact h452DigitPaidExactIterate mixedSchedulePlusFour L mixedPreparedPlusFour B h452MixedPreparedPlusFour516 H

#print axioms h452MixedExactPlusFour516
end BB6.H452
