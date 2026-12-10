import H452StoredWidthQuotient
import CanonicalRenewal
namespace BB6.H452
/-- The arithmetic stored-width quotient uses b-1, corresponding to
physical width w-2. Bank alignment multiplies the local unit by four. -/
inductive SameStoredReserve : Nat → List Nat → List Nat → Prop
  | nil : SameStoredReserve u [] []
  | cons : x%2=y%2 → (x-1)/u=(y-1)/u → SameStoredReserve (4*u) X Y →
      SameStoredReserve u (x::X) (y::Y)

theorem h452ClockBudgetByQuotients {u : Nat} {X Y : List Nat}
    (T : SameStoredReserve u X Y) (U : 0<u) (g : Nat) :
    ClockBudget (g*u) X ↔ ClockBudget (g*u) Y := by
  induction T generalizing g with
  | nil => rfl
  | @cons x y u X Y Par Q T ih =>
    cases T with
    | nil =>
      change x%2=1 ↔ y%2=1
      rw [Par]
    | @cons xx yy _ XX YY PP QQ TT =>
      change (x%2=1 ∧ g*u+1≤x ∧ ClockBudget (4*(g*u)) (xx::XX)) ↔
        (y%2=1 ∧ g*u+1≤y ∧ ClockBudget (4*(g*u)) (yy::YY))
      have K : 4*(g*u)=g*(4*u) := by ac_rfl
      rw [K,Par,ih (by omega) g]
      by_cases P : y%2=1
      · have P' : x%2=1 := Par.trans P
        have G : g*u+1≤x ↔ g*u+1≤y := by
          have A : (g*u+1≤x) ↔ (g≤(x-1)/u) := by
            rw [Nat.le_div_iff_mul_le U]
            omega
          have B : (g*u+1≤y) ↔ (g≤(y-1)/u) := by
            rw [Nat.le_div_iff_mul_le U]
            omega
          rw [A,B,Q]
        rw [G]
      · simp [P]
#print axioms h452ClockBudgetByQuotients
end BB6.H452
