import H452PointwiseClock
import ShallowD2Core
namespace BB6.H452
set_option maxHeartbeats 600000
/-- Joining the marked rail to all the other pointwise guards does not
require reducing a concrete tape or evaluating any large powers. -/
theorem h452ExactPostpayAbstract (R : List Nat) (k v : Nat)
    (B : ClockBudget 507904 (clockSweep 3604480 R))
    (E : R[k]?=some v) (M : 4128767*4^k+1≤v)
    (F : ∀ i (I : i+1<R.length), i≠k → 11993088*4^i+1≤R[i]'(by omega)) :
    ClockBudget 524287 (clockSweep 3604480 R) := by
  have P := (dTwoClockBudgetSweepIff 3604480 507904 R (by decide)).1 B
  have Q : ClockBudget 4128767 R := by
    refine h452ClockBudgetRaisePointwise 4112384 4128767 R P ?_
    intro i I
    by_cases J : i=k
    · subst i
      rw [List.getElem?_eq_getElem (by omega : k<R.length),Option.some.injEq] at E
      simpa only [E] using M
    · exact Nat.le_trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right (4^i) (by decide : 4128767≤11993088)) 1) (F i I J)
  exact (dTwoClockBudgetSweepIff 3604480 524287 R (by decide)).2 Q

#print axioms h452ExactPostpayAbstract
end BB6.H452
