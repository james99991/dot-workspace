import H452TallCutMixed
import H452AffineClockBudget

namespace BB6.H452

private theorem mixedBudgetIff (a : Nat) (rs : List Nat) :
    checkClockBudgetAged a rs=true ↔ ClockBudget a rs := by
  constructor
  · exact checkClockBudgetAgedSound _ _
  · intro H
    induction rs generalizing a with
    | nil => cases H
    | cons w ts ih =>
      cases ts with
      | nil => simpa [checkClockBudgetAged,ClockBudget] using H
      | cons c R =>
        obtain ⟨O,P,B⟩ := H
        simp [checkClockBudgetAged,O,P,ih (4*a) B]

private theorem mixedBudgetNonempty (a : Nat) (rs : List Nat)
    (H : ClockBudget a rs) : rs≠[] := by
  intro E
  rw [E] at H
  exact H.elim

private theorem mixedSweepNonempty (a : Nat) (rs : List Nat)
    (H : ClockBudget a rs) : clockSweep a rs≠[] := by
  intro E
  have P := clockSweep_length a rs
  rw [E] at P
  exact mixedBudgetNonempty a rs H (List.length_eq_zero_iff.mp P.symm)

/-- In an odd nonempty tail, the four checked entries are selected by
the head minimum and the exact payment for the preceding siblings. -/
theorem h452TallMixedDigitExists (p : TallCutEntry) (d : Nat) (D : d<4)
    (B : ClockBudget 0 p.rails) :
    (∃ q,p.nextAnyDigit d=some q) ↔
      (5≤p.head ∧ p.head%2=1) ∧ ClockBudget (4*d) p.rails := by
  rcases d with _ | _ | _ | _ | d
  · have N := mixedBudgetNonempty 0 _ B
    simp only [TallCutEntry.nextAnyDigit,show (0:Nat)≠1 by decide,ite_false,TallCutEntry.nextCutDigit]
    by_cases C : 5≤p.head ∧ p.head%2=1
    · cases E : p.rails with
      | nil => contradiction
      | cons h t => simpa [C,E] using B
    · simp [C]
  · have iff := mixedBudgetIff 4 p.rails
    simp only [TallCutEntry.nextAnyDigit,ite_true,TallCutEntry.nextDigitOne]
    by_cases C : (5≤p.head ∧ p.head%2=1) ∧ ClockBudget 4 p.rails
    · have Ce : (decide (5≤p.head ∧ p.head%2=1) && checkClockBudgetAged 4 p.rails) = true := by
        simp [C.1,iff.mpr C.2]
      rw [ite_eq_left Ce]
      cases E : clockSweep 4 p.rails with
      | nil => exact False.elim (mixedSweepNonempty _ _ C.2 E)
      | cons h t => simp [C]
    · have Ce : ¬((decide (5≤p.head ∧ p.head%2=1) && checkClockBudgetAged 4 p.rails) = true) := by
        simpa [Bool.and_eq_true,iff] using C
      rw [ite_eq_right Ce]
      simp [C]
  · have iff := mixedBudgetIff 8 p.rails
    simp only [TallCutEntry.nextAnyDigit,show (2:Nat)≠1 by decide,ite_false,TallCutEntry.nextCutDigit]
    by_cases C : (5≤p.head ∧ p.head%2=1) ∧ ClockBudget 8 p.rails
    · have Ce : (decide (5≤p.head ∧ p.head%2=1) && checkClockBudgetAged 8 p.rails) = true := by
        simp [C.1,iff.mpr C.2]
      rw [ite_eq_left Ce]
      cases E : clockSweep 8 p.rails with
      | nil => exact False.elim (mixedSweepNonempty _ _ C.2 E)
      | cons h t => simp [C]
    · have Ce : ¬((decide (5≤p.head ∧ p.head%2=1) && checkClockBudgetAged 8 p.rails) = true) := by
        simpa [Bool.and_eq_true,iff] using C
      rw [ite_eq_right Ce]
      simp [C]
  · have iff := mixedBudgetIff 12 p.rails
    simp only [TallCutEntry.nextAnyDigit,show (3:Nat)≠1 by decide,ite_false,TallCutEntry.nextCutDigit,
      TallCutEntry.nextFourth]
    by_cases C : (5≤p.head ∧ p.head%2=1) ∧ ClockBudget 12 p.rails
    · have Ce : p.checkFourth = true := by
        simp [TallCutEntry.checkFourth,C.1,iff.mpr C.2]
      rw [ite_eq_left Ce]
      cases E : clockSweep 12 p.rails with
      | nil => exact False.elim (mixedSweepNonempty _ _ C.2 E)
      | cons h t => simp [C]
    · have Ce : ¬ p.checkFourth = true := by
        simpa [TallCutEntry.checkFourth,Bool.and_eq_true,iff] using C
      rw [ite_eq_right Ce]
      simp [C]
  · omega

/-- At a nonfinal rail, its four-unit capacity bounds the current accumulated address.
This state-relative theorem retains odd widths and refuses truncated subtraction. -/
theorem h452TallMixedScaledGuard (p : TallCutEntry) (h c A d : Nat) (R : List Nat)
    (D : d<4)
    (S : p.head::p.rails=clockSweep (4*A) (h::c::R))
    (B : ClockBudget (4*A) (h::c::R)) :
    (∃ q,p.nextAnyDigit d=some q) ↔
      A+1≤(h-1)/4 ∧ ClockBudget (4*(4*A+d)) (c::R) := by
  change p.head::p.rails=(h-4*A)::clockSweep (4*(4*A)) (c::R) at S
  obtain ⟨E0,E1⟩ := List.cons.inj S
  have Tail : ClockBudget (4*(4*A)) (c::R) := B.2.2
  have B0 : ClockBudget 0 p.rails := by
    rw [E1]
    exact clockBudgetSweep _ 0 _ (by omega) (by simpa using Tail)
  rw [h452TallMixedDigitExists p d D B0,E0,E1,
    h452ClockBudgetSweepIffAdd _ _ _ (by omega) Tail]
  have Parity : (h-4*A)%2=1 := by have O:=B.1; have P:=B.2.1; omega
  have K : 4*(4*A)+4*d=4*(4*A+d) := by rw [Nat.mul_add]
  rw [K]
  simp only [Parity,and_true]
  have W := B.2.1
  rw [Nat.le_div_iff_mul_le (by decide)]
  constructor
  · rintro ⟨L,Rest⟩
    exact ⟨by omega,Rest⟩
  · rintro ⟨L,Rest⟩
    exact ⟨by omega,Rest⟩

#print axioms h452TallMixedDigitExists
#print axioms h452TallMixedScaledGuard
end BB6.H452
