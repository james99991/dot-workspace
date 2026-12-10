import Init.Omega
namespace BB6.H452
/-- Moving a rail two positions outward after paying 188 original units
gives the tall threshold 252 in the original coordinates. -/
theorem h452CanonicalTallWindow (q : Nat) :
    4 ≤ (q-188)/16 ↔ 252≤q := by omega

/-- After paying 220 original units, the short threshold is the same. -/
theorem h452CanonicalShortWindow (q : Nat) :
    2 ≤ (q-220)/16 ↔ 252≤q := by omega

theorem h452CanonicalBothFailWhilePaid (q : Nat) (H : 220≤q ∧ q<252) :
    2 ≤ (q-188)/16 ∧ (q-188)/16<4 ∧ (q-220)/16<2 := by omega

theorem h452CanonicalMeasuredWindow : (251-188)/16=3 ∧ (251-220)/16=1 := by decide

#print axioms h452CanonicalTallWindow
#print axioms h452CanonicalShortWindow
#print axioms h452CanonicalBothFailWhilePaid
end BB6.H452
