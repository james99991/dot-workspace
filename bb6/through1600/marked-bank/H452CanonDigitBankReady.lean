import H452CanonRootedPayerRead
import H452CanonOtherFloorTransport
import H452FullDigitSingleMark
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

def rootedDigitInput (e : Nat → Nat) := clockSweep 4128752 (rootedExitDeep e)

theorem rootedDigitInputLength (e : Nat → Nat) : (rootedDigitInput e).length=1286 :=
  (clockSweep_length _ _).trans (rootedExitDeepLength e)

private theorem paidAfterDebit
    (R : List Nat) (N : 1136+1<R.length)
    (B : ClockBudget 15 (clockSweep 4128752 R))
    (M : R[1136]? = some (fifthExactPayerAt5008-16*h452Normalize33Reserve 1141))
    (F : ∀ i (I : i+1<R.length), i≠1136 → 11993088*4^i+1≤R[i]'(by omega)) :
    digitBankPaid rootedFullDigits (clockSweep 4128752 R) := by
  let V := clockSweep 4128752 R
  have Len : V.length=R.length := clockSweep_length _ _
  have K : V[1136]?=some rootedTriplePayer := by
    have H := h452ClockSweepInterior 4128752 1136 R N
    rw [M] at H
    exact H
  refine h452FullDigitsFromSingleMark V (by omega) B K ?_
  intro i I J
  have S := h452ClockSweepInterior 4128752 i R (by omega)
  change V[i]? = R[i]?.map (fun w => w-4128752*4^i) at S
  rw [List.getElem?_eq_getElem (by omega : i<V.length),
    List.getElem?_eq_getElem (by omega : i<R.length),Option.map_some,Option.some.injEq] at S
  rw [S]
  have P := F i (by omega) J
  have C := Nat.mul_le_mul_right (4^i) (by decide : 19+4128752≤11993088)
  rw [Nat.add_mul] at C
  omega

theorem rootedDigitInputPaid (e : Nat → Nat) (B : ClockBudget 15 (rootedDigitInput e)) :
    digitBankPaid rootedFullDigits (rootedDigitInput e) :=
  paidAfterDebit (rootedExitDeep e) (by rw [rootedExitDeepLength]; decide) B
    (rootedActualPayerIndex e) (rootedOtherRailsFloor e)

#print axioms rootedDigitInputPaid
end BB6.H452.Symbolic.CanonJoin
