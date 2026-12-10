import CanonicalRenewal
import H452SymbolicCore
namespace BB6.H452

inductive H452RailLower : List Nat → List Nat → Prop
  | nil : H452RailLower [] []
  | cons {x y U V} : x≤y → H452RailLower U V → H452RailLower (x::U) (y::V)

theorem H452RailLower.length {U V} (L : H452RailLower U V) :
    U.length=V.length := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem h452Normalize33LeftPaidMono {a b c d a' b' c' d' : Nat}
    (A:a≤a') (B:b≤b') (C:c≤c') (D:d≤d') {U V : List Nat}
    (L : H452RailLower U V) (G : h452Normalize33LeftPaid a b c d U) :
    h452Normalize33LeftPaid a' b' c' d' V := by
  induction L generalizing a b c d a' b' c' d' with
  | nil => exact True.intro
  | @cons u v U V O T ih =>
    obtain ⟨I,J,K,P,Q⟩ := G
    have Len := T.length
    exact ⟨by omega,by omega,by omega,by rw [←Len]; omega,
      ih (by omega) C (by omega) O Q⟩

inductive H452RailEvenOffset : List Nat → List Nat → Prop
  | nil : H452RailEvenOffset [] []
  | cons {x k U V} : H452RailEvenOffset U V →
      H452RailEvenOffset (x::U) ((x+2*k)::V)

theorem h452ClockBudgetEvenOffset (fee : Nat) {U V : List Nat}
    (L : H452RailEvenOffset U V) (B : ClockBudget fee U) :
    ClockBudget fee V := by
  induction L generalizing fee with
  | nil => exact B
  | @cons x k U V T ih =>
    cases T with
    | nil =>
      change x%2=1 at B
      change (x+2*k)%2=1
      omega
    | cons T =>
      obtain ⟨O,P,Q⟩ := B
      exact ⟨by omega,by omega,ih (4*fee) Q⟩

#print axioms h452Normalize33LeftPaidMono
#print axioms h452ClockBudgetEvenOffset
end BB6.H452
