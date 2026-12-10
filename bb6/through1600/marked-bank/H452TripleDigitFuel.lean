import H452StoredWidthQuotient
namespace BB6.H452

/-- At the coarse place b+k, a quotient of 15 followed by k base-four 3s,
with the unread low b digits left as r. This is physical width minus 2. -/
def tripleDigitPayload (b k r : Nat) : Nat := 16*4^(b+k)-4^b+r

theorem h452TripleDigitQuotient (b k r : Nat) (R : r<4^b) :
    tripleDigitPayload b k r / 4^(b+k)=15 := by
  let u := 4^(b+k)
  have UU : 0<u := Nat.pow_pos (by decide)
  have B : 4^b≤u := Nat.pow_le_pow_right (by decide) (by omega)
  have H : u-4^b+r<u := by omega
  change (16*u-4^b+r)/u=15
  rw [show 16*u-4^b+r=(u-4^b+r)+15*u by omega,
      Nat.add_mul_div_right _ _ UU,Nat.div_eq_of_lt H]

theorem h452TripleDebitSequence (b k r : Nat) (R : r<4^b) :
    let x := tripleDigitPayload b k r
    let u := 4^(b+k)
    x/u=15 ∧ (x-4*u)/u=11 ∧ (x-8*u)/u=7 ∧ (x-12*u)/u=3 := by
  dsimp only
  have E := h452TripleDigitQuotient b k r R
  refine ⟨E,?_,?_,?_⟩ <;>
    rw [Nat.mul_comm _ (4^(b+k)),Nat.sub_mul_div,E]

/-- One complete paid triple debits 12 units and moves the unchanged
payload one place shallower. One leading 3 is spent as phase fuel. -/
theorem h452TripleDigitRebase (b k r : Nat) :
    tripleDigitPayload b (k+1) r - 12*4^(b+(k+1)) =
      tripleDigitPayload b k r := by
  have B : 4^b≤4^(b+k) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold tripleDigitPayload
  rw [←Nat.add_assoc,Nat.pow_succ]
  omega

/-- Exact debit over k successive triple blocks, if their machine-level
connectors rebase the marked rail as assumed. The low remainder is untouched. -/
theorem h452TripleDigitTotal (b k r : Nat) :
    tripleDigitPayload b k r - 16*(4^(b+k)-4^b) = 15*4^b+r := by
  have B : 4^b≤4^(b+k) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold tripleDigitPayload
  rw [Nat.mul_sub]
  omega

#print axioms h452TripleDigitQuotient
#print axioms h452TripleDebitSequence
#print axioms h452TripleDigitRebase
#print axioms h452TripleDigitTotal
end BB6.H452
