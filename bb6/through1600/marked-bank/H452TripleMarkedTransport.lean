import H452TripleDigitFuel
import CanonicalRenewal
namespace BB6.H452

theorem h452ClockSweepInterior (k j : Nat) (R : List Nat)
    (I : j+1<R.length) :
    (clockSweep k R)[j]? = (R[j]?).map (fun w => w-k*4^j) := by
  induction j generalizing k R with
  | zero =>
    cases R with
    | nil => simp at I
    | cons h R =>
      cases R with
      | nil => simp at I
      | cons g S => simp [clockSweep]
  | succ j ih =>
    cases R with
    | nil => simp at I
    | cons h R =>
      cases R with
      | nil => simp at I
      | cons g S =>
        have J : j+1<(g::S).length := by simp only [List.length_cons] at *; omega
        change (clockSweep (4*k) (g::S))[j]?=((g::S)[j]?).map (fun w => w-k*4^(j+1))
        rw [ih (4*k) (g::S) J]
        simp only [Nat.pow_succ]
        rw [show 4*k*4^j=k*(4^j*4) by ac_rfl]

/-- At depth j+1 of the original full feed, the marked interior width
pays 12 geometrically aligned units and appears as depth j of the
new feed. Here w is stored width, so its physical payload is w-1. -/
theorem h452TriplePaidRebaseAt (j : Nat) (R : List Nat)
    (I : j+1<R.length) :
    (clockSweep 48 R)[j]? = (R[j]?).map (fun w => w-12*4^(j+1)) := by
  rw [h452ClockSweepInterior 48 j R I,Nat.pow_succ]
  congr 1
  funext w
  rw [show 48*4^j=12*(4^j*4) by omega]

/-- A paid block consumes leading base-four digit 3 from this marked
rail's remainder, if its input is of the stated fuel form. -/
theorem h452TripleStoredFuelStep (b k r : Nat) (R : List Nat)
    (I : b+k+1<R.length)
    (F : R[b+k]?=some (tripleDigitPayload b (k+1) r+1)) :
    (clockSweep 48 R)[b+k]?=some (tripleDigitPayload b k r+1) := by
  rw [h452TriplePaidRebaseAt (b+k) R I,F,Option.map_some]
  congr 1
  have E := h452TripleDigitRebase b k r
  rw [Nat.add_assoc]
  have N : 12*4^(b+k+1)≤tripleDigitPayload b (k+1) r := by
    have B : 4^b≤4^(b+k) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold tripleDigitPayload
    rw [←Nat.add_assoc,Nat.pow_succ]
    omega
  simp only [Nat.add_assoc] at E N ⊢
  omega

#print axioms h452ClockSweepInterior
#print axioms h452TriplePaidRebaseAt
#print axioms h452TripleStoredFuelStep
end BB6.H452
