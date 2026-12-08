import H452NextGapBudget
import H452NextGapCombined
import MixedStripMark
namespace BB6.H452
set_option exponentiation.threshold 4096

/-- After the proved gap sweep, a combined inherited reserve is exactly
the required physical-width reserve for the next three rounds. -/
theorem h452GapSweepCombinedPayer (j i : Nat) (R : List Nat)
    (I : i+1<R.length)
    (H : h452CombinedGapBill j i≤R[i]'(by omega)) :
    (192*4^(j-1)-4)*4^(15+i)+2≤
      (clockSweep 3074958752 R)[i]'(by rw [clockSweep_length]; omega)+1 := by
  rw [h452ClockSweepNonlastAt _ _ _ I]
  unfold h452CombinedGapBill at H
  rw [Nat.add_mul,Nat.mul_assoc,←Nat.pow_add] at H
  omega

private theorem h452GapClockSweepLast (q : Nat) (R : List Nat) (i : Nat)
    (I : i+1=R.length) :
    (clockSweep q R)[i]'(by rw [clockSweep_length]; omega)=R[i]'(by omega)+q*4^i := by
  induction i generalizing q R with
  | zero =>
    cases R with
    | nil => simp at I
    | cons h R =>
      cases R with
      | nil => simp [clockSweep]
      | cons x R => simp at I
  | succ i ih =>
    cases R with
    | nil => simp at I
    | cons h R =>
      cases R with
      | nil => simp at I
      | cons x R =>
        have K := ih (4*q) (x::R) (by simp only [List.length_cons] at I ⊢; omega)
        simp only [clockSweep,List.getElem_cons_succ,Nat.pow_succ]
        rw [show q*(4^i*4)=(4*q)*4^i by ac_rfl]
        exact K

/-- The gap terminal wall accrues the whole final debit. Unlike a
nonterminal wall, its hypothesis has no additional gap debit. -/
theorem h452GapSweepTerminal (k : Nat) (R : List Nat) (L : R.length=348)
    (H : 4^363+16*4^(363+k)+1≤R[347]'(by omega)+3074958752*4^347) :
    4^363+16*4^(363+k)+2≤
      (clockSweep 3074958752 R)[347]'(by rw [clockSweep_length]; omega)+1 := by
  rw [h452GapClockSweepLast _ _ _ (by omega)]
  exact Nat.succ_le_succ H

#print axioms h452GapSweepCombinedPayer
#print axioms h452GapSweepTerminal
end BB6.H452
