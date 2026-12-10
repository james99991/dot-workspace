import H452CanonPayerIndex
import H452CanonExactPayerClosed
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

theorem h452ClockBudgetInteriorAt (fee : Nat) (R : List Nat)
    (B : ClockBudget fee R) (i : Nat) (I : i+1<R.length) :
    fee*4^i+1 ≤ R[i]'(by omega) := by
  induction i generalizing R fee with
  | zero =>
    cases R with
    | nil => simp at I
    | cons h R =>
      cases R with
      | nil => simp at I
      | cons g R =>
        simpa using (show h%2=1 ∧ fee+1≤h ∧ ClockBudget (4*fee) (g::R) from B).2.1
  | succ i ih =>
    cases R with
    | nil => simp at I
    | cons h R =>
      cases R with
      | nil => simp at I
      | cons g R =>
        have H := (show h%2=1 ∧ fee+1≤h ∧ ClockBudget (4*fee) (g::R) from B).2.2
        have K := ih (4*fee) (g::R) H (by simp only [List.length_cons] at *; omega)
        simp only [List.getElem_cons_succ,Nat.pow_succ]
        simpa only [Nat.mul_assoc,Nat.mul_left_comm 4 fee _,Nat.mul_comm 4 (4^i)] using K

/-- On a right bank whose third old rail was read at the measured
entry, the canonical transfer necessarily leaves the outlier under
the common 252-unit guard. The rest of the bank is irrelevant. -/
theorem h452CanonicalExactGateFails (X : H452Normalize33Tape) (W : List Nat)
    (x : Nat) (U : List Nat) (N : U≠[])
    (E : X.R=x::fifthExactPayerAt5008::U)
    (L : h452Normalize33LeftPaid X.a X.b X.c X.d W)
    (K : W.length=1141) :
    let Y := h452Normalize33Result X W
    let V := (2*Y.p+13)::Y.R
    (1143+1<V.length) → ¬ ClockBudget 252 V := by
  intro Y V Len B
  have E' := h452CanonicalThirdOldExact X W x fifthExactPayerAt5008 U N E L
  dsimp only at E'
  rw [K] at E'
  change V[1143]? = some _ at E'
  have I : 1143<V.length := by omega
  rw [List.getElem?_eq_getElem I,Option.some.injEq] at E'
  have H := h452ClockBudgetInteriorAt 252 V B 1143 Len
  rw [E'] at H
  have P : 0 < (4:Nat)^1143 := Nat.pow_pos (by decide)
  have T : 252 ≤ reserveAt ((fifthExactPayerAt5008-16*h452Normalize33Reserve 1141)-1) 1143 :=
    (Nat.le_div_iff_mul_le P).2 (by omega)
  rw [h452FifthExactPayerAfterCanonical] at T
  omega

#print axioms h452ClockBudgetInteriorAt
#print axioms h452CanonicalExactGateFails
end BB6.H452
