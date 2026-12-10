import H452CanonEntryJoin
import H452ContextRoot5008
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- The blank run safely completes the main bank transfer in its fifth repair. -/
theorem blankH452ThroughCanonical42661 :
    ∃ n e t, 10^784≤n ∧ t+1141+72*4^151=72*4^1292 ∧
      MacroAt (n+586666361184331992845312358261900910382822897375789640183208449414061814331840971380818444142+t)
        (h452Normalize33Frame (h452Normalize33Result (RX e) (WX e)) [] [(.O,1)]) := by
  obtain ⟨n,e,B,H⟩ := blankH452ThroughContext5008
  change MacroAt (n+586666361184331992845312358261900910382822897375789640183208449414061814331840971380818444142) (interp e (addLeftContext deepC ContextPart5008Done)) at H
  have H' := (congrArg (MacroAt _) (entryShape e)).mp H
  have N : (RX e).R≠[] := by intro I; have L := RXL e; rw [I] at L; contradiction
  have G := h452Normalize33GuardsOfReserve (RX e) (WX e) N (rightPays e) (leftPays e)
  obtain ⟨t,T,Out⟩ := bH452NormalizeTallShortSweep (RX e) (WX e) [(.O,1)] G H'
  rw [WXL,RXL] at T
  exact ⟨n,e,t,B,T,Out⟩

#print axioms blankH452ThroughCanonical42661

end BB6.H452.Symbolic.CanonJoin
