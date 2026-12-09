import H452TallClosedFast
import H452TallNominalClosed
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096

theorem h452TallClosed812Matches :
    h452TallFastEndpoint 812 tallBatch0to32Source=tallBatch800to812Target := by
  decide +kernel

/-- An independent single-guard proof of the same complete 812-cut
machine segment, with the very same stored endpoint. -/
theorem h452NominalTallViaClosedGuard (d : Nat) (T : List (TokL × Nat))
    (H : MacroAt (tallBatch0to32Source.frame d T).time (tallBatch0to32Source.frame d T).config) :
    MacroAt (tallBatch800to812Target.frame d T).time (tallBatch800to812Target.frame d T).config := by
  have E := h452TallFastExact 812 tallBatch0to32Source (by decide) h452NominalTall812Pays
  rw [h452TallClosed812Matches] at E
  exact h452TallFourthRun_sound _ _ _ (h452TallFourthRun_frame _ _ _ d T E) H

#print axioms h452TallClosed812Matches
#print axioms h452NominalTallViaClosedGuard
end BB6.H452
