import H452BClockQuotients
namespace BB6.H452

/-- Arithmetic coordinate of a physical width, prior to any parity check. -/
def reserveAt (payload depth : Nat) : Nat := payload / 4^depth

/-- A rail moved one place farther from the head needs no remainder data. -/
theorem h452ReserveDeeper (x d : Nat) :
    reserveAt x (d+1) = reserveAt x d / 4 := by
  simp only [reserveAt, Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- At the finer depth, exactly one base-four digit was lost by projection. -/
theorem h452ReserveShallower (x d : Nat) :
    reserveAt x d =
      4 * reserveAt x (d+1) + reserveAt x d % 4 := by
  rw [h452ReserveDeeper]
  have E := Nat.mod_add_div (reserveAt x d) 4
  omega

/-- An aligned debit changes the quotient but not its remainder. -/
theorem h452ReserveDebit (x d fee : Nat) (H : fee * 4^d ≤ x) :
    reserveAt x d = reserveAt (x-fee*4^d) d + fee ∧
    x % 4^d = (x-fee*4^d) % 4^d := by
  have P : 0 < (4:Nat)^d := Nat.pow_pos (by decide)
  have E : x = (x-fee*4^d) + fee*4^d := by omega
  constructor
  · unfold reserveAt
    calc
      x / 4^d = ((x-fee*4^d)+fee*4^d)/4^d :=
        congrArg (· / 4^d) E
      _ = _ := Nat.add_mul_div_right _ _ P
  · calc
      x % 4^d = ((x-fee*4^d)+fee*4^d)%4^d :=
        congrArg (· % 4^d) E
      _ = _ := by simp

/-- Exact rightward coarse projection for an aligned paid rail. -/
theorem h452ReservePaidDeeper (x d fee : Nat) (H : fee*4^d ≤ x) :
    reserveAt (x-fee*4^d) (d+1) = (reserveAt x d-fee)/4 := by
  rw [h452ReserveDeeper, (h452ReserveDebit x d fee H).1, Nat.add_sub_cancel]

/-- When the same rail moves toward the head after payment, its finer
digit is still needed. Payment at the old index does not change it. -/
theorem h452ReservePaidShallower (x d fee : Nat) (H : fee*4^(d+1) ≤ x) :
    reserveAt (x-fee*4^(d+1)) d =
      4*(reserveAt x (d+1)-fee) + reserveAt x d % 4 := by
  have E : fee*4^(d+1)= (4*fee)*4^d := by rw [Nat.pow_succ]; ac_rfl
  have T := (h452ReserveDebit x d (4*fee) (by rwa [← E])).1
  rw [←E] at T
  have G := h452ReserveShallower x d
  have P := (h452ReserveDebit x (d+1) fee H).1
  omega

/-- Equal quotients at the coarse depth do not suffice to test a
short-core threshold of 2 after moving one place toward the head. -/
theorem h452ShallowerThresholdNoQuotient (d : Nat) :
    ∃ x y, reserveAt x (d+1) = reserveAt y (d+1) ∧
      reserveAt x d < 2 ∧ 2 ≤ reserveAt y d ∧
      x % 2 = y % 2 := by
  have P : 0 < (4:Nat)^d := Nat.pow_pos (by decide)
  refine ⟨0,2*4^d,?_,?_,?_,?_⟩
  · simp only [reserveAt, Nat.zero_div]
    symm
    rw [Nat.div_eq_of_lt]
    rw [Nat.pow_succ]
    omega
  · simp [reserveAt]
  · simp [reserveAt,Nat.mul_div_cancel _ P]
  · omega

/-- The two payment guards at the finer clock index need only two
units in the coarser clock: the total fee 8 is divisible by 4. -/
theorem h452TwoTallShallowerIff (x d : Nat) :
    (4 ≤ reserveAt x d ∧ 4 ≤ reserveAt x d - 4) ↔
      2 ≤ reserveAt x (d+1) := by
  have E := h452ReserveShallower x d
  have R := Nat.mod_lt (reserveAt x d) (by decide : 0 < 4)
  omega

/-- If the deep rail blocked the first tall guard but funds the two
shallower tall guards, on restoring the old index it blocks short. -/
theorem h452TallSlipBlocksShort (x d : Nat)
    (F : reserveAt x (d+1) < 4)
    (G : 4 ≤ reserveAt x d ∧ 4 ≤ reserveAt x d - 4) :
    2*4^(d+1) ≤ x ∧ reserveAt (x-2*4^(d+1)) (d+1) < 2 := by
  have A := (h452TwoTallShallowerIff x d).1 G
  have B : 2*4^(d+1) ≤ x :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<(4:Nat)))).1 A
  have C := (h452ReserveDebit x (d+1) 2 B).1
  exact ⟨B,by omega⟩

#print axioms h452TwoTallShallowerIff
#print axioms h452TallSlipBlocksShort
#print axioms h452ReserveDeeper
#print axioms h452ReservePaidShallower
#print axioms h452ShallowerThresholdNoQuotient
end BB6.H452
