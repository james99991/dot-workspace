import H452StoredWidthQuotient
namespace BB6.H452
/-- Quotients above a known upper bound on the unpaid future debit
can be identified without losing the correctness of later guards. -/
theorem h452ReserveCapDebit (h q fee : Nat) :
    min (h-fee) (q-fee) = min h q-fee := by omega

theorem h452ReserveCapTest (h q fee : Nat) (F : fee≤h) :
    fee≤min h q ↔ fee≤q := by omega

/-- Two widths sharing a capped quotient, not necessarily the actual
quotient, make the same bounded aligned guard decision. They continue
to share the capped quotient after paying that guard. No real-time
bound on future fees is asserted by this theorem. -/
theorem h452ReserveCapPaired (h fee u x y : Nat)
    (U : 0<u) (X : 2≤x) (Y : 2≤y) (F : fee≤h)
    (Q : min h (reserveQuotient u x) = min h (reserveQuotient u y)) :
    (fee*u+2≤x ↔ fee*u+2≤y) ∧
      min (h-fee) (reserveQuotient u (x-fee*u)) =
        min (h-fee) (reserveQuotient u (y-fee*u)) := by
  constructor
  · rw [h452ReserveGuard fee u x U X,h452ReserveGuard fee u y U Y,
        ←h452ReserveCapTest h _ fee F,←h452ReserveCapTest h (reserveQuotient u y) fee F,Q]
  · rw [h452ReserveAlignedDebit,h452ReserveAlignedDebit,
        h452ReserveCapDebit,h452ReserveCapDebit,Q]

#print axioms h452ReserveCapPaired
end BB6.H452
