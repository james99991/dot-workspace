import H452QuarterMargin

namespace BB6.H452
set_option exponentiation.threshold 4096

/-- The actual guarded corridor measures a quarter at depth i+4,
so the physical floor uses exponent i+3, not i+4. -/
theorem h452MarkedDeepReserveIff (i t : Nat) :
    h452QuarterCredit 17 (i+4) (44*4^(i+2)+2*t+2) ↔ 12*4^(i+2)≤t := by
  rw [show i+4=(i+3)+1 by omega,h452QuarterCreditAtPositiveDepth _ _ _ (by decide),
    show i+3=(i+2)+1 by omega,Nat.pow_succ]
  omega

theorem h452MarkedBottomReserveIff (i t : Nat) :
    7*4^(i+4)/2+67108868≤44*4^(i+2)+2*t+2 ↔
      6*4^(i+2)+33554433≤t := by
  rw [show i+4=(i+2)+2 by omega,Nat.pow_add,show (4:Nat)^2=16 by decide]
  omega

theorem h452MarkedOlderReserveIff (j i t : Nat) :
    h452QuarterCredit 13 (j+17+i) (44*4^(j+15+i)+2*t+2) ↔
      4*4^(j+15+i)≤t := by
  rw [show j+17+i=(j+16+i)+1 by omega,
    h452QuarterCreditAtPositiveDepth _ _ _ (by decide),
    show j+16+i=(j+15+i)+1 by omega,Nat.pow_succ]
  omega

theorem h452MarkedExactReserveIff (D w : Nat) :
    3*(44*D+2*w+2)+76250530=136*D ↔ 3*w+38125268=2*D := by omega

theorem h452MarkedSmallReservesIff (g l : Nat) :
    (67109090≤44*4^1+2*g+2 ↔ 33554456≤g) ∧
    (70≤44*4^0+2*l+2 ↔ 12≤l) := by
  simp only [Nat.pow_zero,Nat.pow_one,Nat.mul_one]
  omega

theorem h452MarkedHeadReserveIff (D x : Nat) (_P : 1≤D) :
    1045*(1024*D)/8≤3*(1216*D+2*x-1)+775823 ↔
      65056*D≤3*x+387910 := by omega

/-- Conditional algebra for a matched rail, not a proof of ancestry
or of the hypotheses on its next debit and scale. -/
theorem h452MarkedFloorSlackStep (base beta t delta : Int) :
    (4*t+delta)-4*base-beta = 4*(t-base-beta)+delta+3*beta := by omega

theorem h452MarkedDefectStep (D w delta : Int) :
    3*(4*w+delta)+38125268-2*(4*D) =
      4*(3*w+38125268-2*D)+3*(delta-38125268) := by omega

theorem h452MarkedDefectZeroStepIff (D w delta : Int)
    (Mark : 3*w+38125268=2*D) :
    (3*(4*w+delta)+38125268=2*(4*D)) ↔ delta=38125268 := by omega

/-- A carried rail receiving only debits cannot be the exact
next marked rail when its calibrated scale strictly grows. A closure
proof must exhibit a refill, a new rail, or a different class. -/
theorem h452MarkedDebitCannotMeetLargerScale (D D' w w' : Nat)
    (Mark : 3*w+38125268=2*D) (Larger : D<D') (Debit : w'≤w) :
    3*w'+38125268≠2*D' := by omega

#print axioms h452MarkedDebitCannotMeetLargerScale
#print axioms h452MarkedDeepReserveIff
#print axioms h452MarkedBottomReserveIff
#print axioms h452MarkedOlderReserveIff
#print axioms h452MarkedExactReserveIff
#print axioms h452MarkedSmallReservesIff
#print axioms h452MarkedHeadReserveIff
#print axioms h452MarkedFloorSlackStep
#print axioms h452MarkedDefectStep
#print axioms h452MarkedDefectZeroStepIff
end BB6.H452
