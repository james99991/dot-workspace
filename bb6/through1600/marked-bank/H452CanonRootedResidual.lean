import H452CanonJoinFinishExit
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def rootedExitDeep (e : Nat → Nat) : List Nat :=
  (h452Normalize33Result (RX e) (WX e)).R.drop 6

/-- All six dropped front words shift the aligned reserve. The 220-unit
connector debit leaves 31 aligned units on the authentic residual bank. -/
theorem rootedExitDeepBudget (e : Nat → Nat) :
    ClockBudget 507904 (clockSweep 3604480 (rootedExitDeep e)) := by
  let X := RX e
  let V := WX e
  let Y := h452Normalize33Result X V
  have NX : X.R≠[] := by
    intro I
    have H := RXL e
    change X.R.length=151 at H
    rw [I] at H
    contradiction
  obtain ⟨_,_,P⟩ := h452Normalize33GuardsAndEndBudget 251 X V NX (rightPays251 e) (leftPays251 e)
  have L : Y.R.length=1292 := by
    change (h452Normalize33Result (RX e) (WX e)).R.length=1292
    rw [h452CanonicalResultRightLength,RXL,WXL]
  have B := h452CanonicalBudgetDrop 1004 Y.R P 6 (by omega)
  change ClockBudget 4112384 (rootedExitDeep e) at B
  exact (dTwoClockBudgetSweepIff 3604480 507904 (rootedExitDeep e) (by decide)).2 B

#print axioms rootedExitDeepBudget
end BB6.H452.Symbolic.CanonJoin
