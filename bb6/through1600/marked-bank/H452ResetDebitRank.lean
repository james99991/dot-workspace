import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Decide

namespace BB6.H452

/-- Only a lower bound on the loss is needed. The remainder of the
critical rail may move independently, and other widths may grow. -/
theorem h452ResetRankDecrease (before after : Nat)
    (D : after+4≤before) :
    after/4 < before/4 := by omega

/-- Exact geometric debits on a physical rail imply the normalized
whole-unit obligation without comparing its remainder explicitly. -/
theorem h452ResetPhysicalDebitToBudget (u before after : Nat)
    (U : 0<u) (D : after+4*u≤before) :
    after/u+4≤before/u := by
  apply (Nat.le_div_iff_mul_le U).2
  rw [Nat.add_mul]
  have A : (after/u)*u≤after := Nat.div_mul_le_self after u
  omega

/-- A three-unit debit causes a four-unit decrease when it borrows
from the critical rail's remainder. This is the branch-sensitive
guard, rather than a false requirement of four physical units. -/
theorem h452ResetBorrowDropsFour (u before debit : Nat)
    (U : 0<u) (C : 4≤before/u) (F : debit/u=3)
    (B : before%u<debit%u) :
    (before-debit)/u+4=before/u := by
  let r := u+before%u-debit%u
  have P₁ := Nat.mod_add_div' before u
  have P₂ := Nat.mod_add_div' debit u
  rw [F] at P₂
  have K : (before/u-4)*u+4*u=(before/u)*u := by
    rw [←Nat.add_mul,Nat.sub_add_cancel C]
  have L := Nat.mod_lt debit U
  have R : r<u := by dsimp only [r]; omega
  have E : before-debit=r+(before/u-4)*u := by
    dsimp only [r]
    omega
  rw [E,Nat.add_mul_div_right _ _ U,Nat.div_eq_of_lt R]
  omega

/-- A fixed-scale branch with at least four whole units of debit
cannot repeat more than before/4 times. A reset that changes scale
or decisive rail must be handled by a separate continuation lemma. -/
theorem h452ResetDebitRepeatBound (before after repeats : Nat)
    (D : after+4*repeats≤before) :
    repeats≤before/4 := by omega

/-- The measured normalized donor budgets are both below the
ordinary 14-unit rail guard. The second still pays one four-unit
debit in this coordinate, not two. This pins no actual next branch. -/
theorem h452ResetObservedBudgetArithmetic :
    10<14 ∧ 6<14 ∧ 6/4<10/4 ∧ 4≤6 ∧ 6<8 := by decide

#print axioms h452ResetRankDecrease
#print axioms h452ResetDebitRepeatBound
#print axioms h452ResetPhysicalDebitToBudget
#print axioms h452ResetBorrowDropsFour
end BB6.H452
