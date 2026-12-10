import Init
namespace BB6.H452
def reserveQuotient (unit w : Nat) := (w-2)/unit
def reserveResidue (unit w : Nat) := (w-2)%unit

theorem h452ReserveGuard (g unit w : Nat) (U : 0<unit) (W : 2≤w) :
    g*unit+2≤w ↔ g≤reserveQuotient unit w := by
  unfold reserveQuotient
  rw [Nat.le_div_iff_mul_le U]
  omega

theorem h452ReserveAlignedDebit (g unit w : Nat) :
    reserveQuotient unit (w-g*unit) = reserveQuotient unit w-g := by
  unfold reserveQuotient
  rw [Nat.sub_right_comm w (g*unit) 2,Nat.mul_comm g unit,Nat.sub_mul_div]

/-- At a non-aligned guard, the discarded remainder matters only when
the quotient exactly equals the guard's coarse term. -/
theorem h452ReserveFineGuard (g r unit w : Nat) (U : 0<unit) (R : r<unit)
    (W : 2≤w) :
    g*unit+r+2≤w ↔
      g<reserveQuotient unit w ∨
      (g=reserveQuotient unit w ∧ r≤reserveResidue unit w) := by
  let q := reserveQuotient unit w
  let s := reserveResidue unit w
  have E : s+unit*q=w-2 := Nat.mod_add_div (w-2) unit
  have S : s<unit := Nat.mod_lt _ U
  change _ ↔ g<q ∨ (g=q ∧ r≤s)
  by_cases G : g<q
  · have K : (g+1)*unit≤q*unit := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at K
    rw [Nat.mul_comm q unit] at K
    constructor
    · intro _; exact Or.inl G
    · intro _; omega
  · by_cases H : g=q
    · subst g
      rw [Nat.mul_comm q unit]
      omega
    · have K : (q+1)*unit≤g*unit := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q unit] at K
      omega

#print axioms h452ReserveGuard
#print axioms h452ReserveAlignedDebit
#print axioms h452ReserveFineGuard
end BB6.H452
