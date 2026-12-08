/-- Shifting one slot deeper while quadrupling the D2 scale does
not change that word's debit. This is the aging recurrence's
local arithmetic statement, not an all-time safety theorem. -/
theorem dTwoAgingKeepsDebit (D j : Nat) :
    (4*(D*4^j))/4^(j+1)=D := by
  rw [Nat.pow_succ]
  rw [show 4*(D*4^j)=D*(4^j*4) by ac_rfl]
  exact Nat.mul_div_cancel _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))

/-- The first failing cycle is exact, including the case where
the word already fails before taking any ordinary step. -/
def dTwoAgingDeadline (w guard debit : Nat) : Nat :=
  if w<guard then 0 else (w-guard)/debit+1

theorem dTwoAgingDeadlineSpec (w guard debit : Nat) (G : 0<guard) (D : 0<debit) :
    (∀ t, t<dTwoAgingDeadline w guard debit → guard≤w-t*debit) ∧
    w-(dTwoAgingDeadline w guard debit)*debit<guard := by
  by_cases W : w<guard
  · simp [dTwoAgingDeadline,W]
  · have EW : guard≤w := by omega
    let q := (w-guard)/debit
    let r := (w-guard)%debit
    have X : w=guard+q*debit+r := by
      have E := Nat.div_add_mod (w-guard) debit
      dsimp [q,r]
      rw [Nat.mul_comm debit] at E
      omega
    have R : r<debit := Nat.mod_lt _ D
    rw [dTwoAgingDeadline,ite_eq_right W]
    change (∀ t, t<q+1 → guard≤w-t*debit) ∧ w-(q+1)*debit<guard
    constructor
    · intro t HT
      have Y := Nat.mul_le_mul_right debit (show t≤q by omega)
      omega
    · rw [Nat.add_mul,Nat.one_mul]
      omega

/-- A sufficiently large newly retired head pays the full ordinary
reserve through age 278. At age 279 it fails even the weaker first
arc reserve, so an indefinitely ordinary suffix is impossible
whenever the fresh-head recurrence continues to apply. -/
theorem dTwoRetiredHeadDeadline (D : Nat) (D0 : 30500218≤D) (he : D%4=0) :
    (∀ a, a≤278 → 7*D/2+2≤agedHeadWidth D a) ∧
    agedHeadWidth D 279<D+2 := by
  refine ⟨?_,(agedHeadFirstShort D D0 he).2.2.2⟩
  intro a ha
  unfold agedHeadWidth
  have H := Nat.mul_le_mul_right (7*D/2) ha
  omega

#print axioms dTwoAgingKeepsDebit
#print axioms dTwoAgingDeadlineSpec
#print axioms dTwoRetiredHeadDeadline
