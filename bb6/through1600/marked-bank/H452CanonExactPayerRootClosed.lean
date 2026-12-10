import H452ContextRoot5008
import H452CanonExactPayerClosed
namespace BB6.H452.Symbolic
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0

/-- Slot 7 on the right, the third W bank rail, is untagged at the
authentic 5,008-call checkpoint. The later sweep has yet to be joined. -/
theorem blankH452AtExactPayer5008 :
    ∃ n s, 10^784≤n ∧
      MacroAt (n+586666361184331992845312358261900910382822897375789640183208449414061814331840971380818444142) s ∧
      s.R[7]?=some (.W,fifthExactPayerAt5008) := by
  obtain ⟨n,e,T,H⟩ := blankH452ThroughContext5008
  refine ⟨n,_,T,H,?_⟩
  change (evalR e Context5008Done.R)[7]?=_
  rfl

#print axioms blankH452AtExactPayer5008
end BB6.H452.Symbolic
