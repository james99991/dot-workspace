import H452RootedFullDigits
import H452DigitPrefixEndpoint
import H452TripleMarkedTransport
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-- Only one interior width needs its exact value. The other widths
can remain symbolic if they exceed the simple uniform floor. -/
theorem h452FullDigitsFromSingleMark (R : List Nat)
    (N : 1136<R.length) (B : ClockBudget 15 R)
    (H : R[1136]?=some rootedTriplePayer)
    (F : ∀ i (I : i+1<R.length), i≠1136 → 19*4^i+1≤R[i]'(by omega)) :
    digitBankPaid rootedFullDigits R := by
  apply h452DigitClosedPrepay rootedFullDigits R (by simpa only [rootedFullDigitsLength] using N)
  apply h452DigitPlanFromPointwise rootedFullDigits 0 15 R B
  intro i I
  rw [Nat.zero_add]
  by_cases E : i=1136
  · subst i
    rw [List.getElem?_eq_getElem N,Option.some.injEq] at H
    rw [H]
    exact rootedFullDigitsMarkPaid
  · have K := h452DigitFloorEasy rootedFullDigits i rootedFullDigitsBound
    have Q := F i I E
    have P : 0<(4:Nat)^i := Nat.pow_pos (by decide)
    omega

private theorem droppedHead (R : List Nat) (i : Nat) :
    (R.drop i)[0]? = R[i]? := by
  rw [List.getElem?_drop,Nat.add_zero]

/-- The selected bank schedule spends the exact mark down to W10,
irrespective of the values of the other retained widths. -/
theorem h452FullDigitsExactExposedWidth (R : List Nat)
    (N : 1136+1<R.length) (H : R[1136]?=some rootedTriplePayer) :
    (digitBankRun rootedFullDigits R)[0]?=some 9 := by
  let D := R.drop 1136
  have E : D.length = R.length-1136 := List.length_drop
  have P : 1<D.length := by omega
  have K : D[0]?=some rootedTriplePayer := (droppedHead R 1136).trans H
  rw [h452DigitPrefixEndpoint,rootedFullDigitsLength]
  change ((clockSweep (16*digitPrefixValue rootedFullDigits) D)[0]?)=some 9
  have G := h452ClockSweepInterior (16*digitPrefixValue rootedFullDigits) 0 D P
  simp only [Nat.pow_zero,Nat.mul_one] at G
  rw [G,K]
  change some (rootedTriplePayer-16*digitPrefixValue rootedFullDigits)=some 9
  rw [rootedFullDigitsMarkResidual]
  congr 1

#print axioms h452FullDigitsFromSingleMark
#print axioms h452FullDigitsExactExposedWidth
end BB6.H452
