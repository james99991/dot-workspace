import H452SymbolicToActive
import H452SymbolicActive40

namespace BB6.H452.Symbolic
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private theorem join : actualRepairToActiveOut=actualRepairActiveIn := rfl

/-- Compose the repaired-prefix schedule with the first reads of an
unknown tape width. This is still a conditional prepared-seed result. -/
theorem h452RepairThrough4841Symbolic (env : Nat → Nat) (n : Nat)
    (At : MacroAt n (interp env actualRepairToActiveIn)) :
    MacroAt (n+572916368344074211763000349865137607795725485718544570491414501380919740558438448614080369) (interp env actualRepairActiveOut) := by
  have P := actualRepairToActiveSound env n At
  rw [join] at P
  have Q := actualRepairActiveSound env _ P
  rw [Nat.add_assoc] at Q
  exact Q

#print axioms h452RepairThrough4841Symbolic
end BB6.H452.Symbolic
