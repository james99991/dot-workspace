import H452ReserveQuotient
namespace BB6.H452

/-- Two widths at different depths make the same arithmetic guard
decision whenever their normalized available reserves agree.
This does not compare the head/parity checks. -/
theorem h452CommonReserveGuard (d e a b q : Nat)
    (A : 2≤a) (B : 2≤b) (Eq : (a-2)/4^d=(b-2)/4^e) :
    (q*4^d+2≤a) ↔ (q*4^e+2≤b) := by
  rw [h452DebitGuardQuotient,h452DebitGuardQuotient,Eq]
  simp [A,B]

/-- Rebase a common reserve across two geometries at once. The
quotient match persists after the same paid debit even if the
residue, depth, and physical widths all differ. -/
theorem h452CommonReserveAfterDebit
    (d e a b a' b' q : Nat)
    (A : a=a'+4^d*q) (B : b=b'+4^e*q)
    (L : 2≤a') (R : 2≤b')
    (Eq : (a-2)/4^d=(b-2)/4^e) :
    (a'-2)/4^d=(b'-2)/4^e := by
  rw [(h452FloorReserveDrop d a a' q A L).1,
      (h452FloorReserveDrop e b b' q B R).1] at Eq
  exact Nat.add_right_cancel Eq

#print axioms h452CommonReserveGuard
#print axioms h452CommonReserveAfterDebit
end BB6.H452
