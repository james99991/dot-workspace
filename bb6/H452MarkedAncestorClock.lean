import Lean
namespace BB6.H452

/-- Arithmetic transfer of the marked rail from the measured
two-repair lineage. Here E is half the ordinary debit scale D.
The two repair transfer laws are numerical inputs, not machine
theorems. An actual proof must connect them to the same rail. -/
theorem h452MarkedRailAfterTwoTransfers (E t a b c m : Nat)
    (K : 152501060≤E)
    (Initial : 6*t=10*E+30500212)
    (RepairA : a=4*t+12*E-30500208)
    (Step : b=a-7*E)
    (RepairB : c=4*b+400*E+15250090)
    (Aging : m=c-63*(7*E)) :
    6*a+61000400=112*E ∧
    6*b+61000400=70*E ∧
    6*c+152501060=2680*E ∧
    3*m+76250530=17*E := by
  repeat' apply And.intro
  all_goals omega

/-- The receiving rail is exactly the marked residue in the
calibrated later D2 entry, if the ancestor transfers were the
two stated ones. -/
theorem h452MarkedRailGivesLaterD2 (j t a b c m : Nat)
    (Initial : 6*t=10*(8*4^(j+14))+30500212)
    (RepairA : a=4*t+12*(8*4^(j+14))-30500208)
    (Step : b=a-7*(8*4^(j+14)))
    (RepairB : c=4*b+400*(8*4^(j+14))+15250090)
    (Aging : m=c-63*(7*(8*4^(j+14)))) :
    3*m+76250530=136*4^(j+14) := by
  have K : 4^14≤(4:Nat)^(j+14) := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)
  have K' : 152501060≤8*4^(j+14) := by
    exact Nat.le_trans (by decide : 152501060≤8*4^14) (Nat.mul_le_mul_left 8 K)
  have E := (h452MarkedRailAfterTwoTransfers _ t a b c m K' Initial RepairA Step RepairB Aging).2.2.2
  omega

#print axioms h452MarkedRailAfterTwoTransfers
#print axioms h452MarkedRailGivesLaterD2
end BB6.H452
