import H452ReserveBisimulation
namespace BB6.H452

/-- At the large ordinary scales, the fresh head always retires
with 3909 units above the two-cell floor, even though its exact
physical width and remainder depend on scale. -/
theorem h452FreshReserve (Q : Nat) (G : 262144≤Q) :
    (294784*Q+4824759-dTwoHeadCharge Q)/(64*Q)=3909 := by
  have P : 0<64*Q := by omega
  apply Nat.le_antisymm
  · have K : (294784*Q+4824759-dTwoHeadCharge Q)/(64*Q)<3910 := by
      apply (Nat.div_lt_iff_lt_mul P).2
      unfold dTwoHeadCharge
      omega
    omega
  · apply (Nat.le_div_iff_mul_le P).2
    unfold dTwoHeadCharge
    omega

#print axioms h452FreshReserve
end BB6.H452
