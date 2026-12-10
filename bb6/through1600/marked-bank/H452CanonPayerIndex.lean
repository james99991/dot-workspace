import H452CanonBankOffset
namespace BB6.H452
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private theorem canonWritesLen (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length = W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

private theorem canonAgeLen (k : Nat) (W : List Nat) :
    (h452Normalize33Age k W).length = W.length := by
  induction W generalizing k with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Age,List.length_cons,ih]

/-- The third old right rail is retained exactly after the entire
canonical transfer. This needs no knowledge of the individual
widths deposited ahead of it. -/
theorem h452CanonicalThirdOldExact (X : H452Normalize33Tape) (W : List Nat)
    (x z : Nat) (U : List Nat) (N : U≠[])
    (E : X.R=x::z::U)
    (L : h452Normalize33LeftPaid X.a X.b X.c X.d W) :
    let Y := h452Normalize33Result X W
    ((2*Y.p+13)::Y.R)[W.length+2]? =
      some (z-16*h452Normalize33Reserve W.length) := by
  have NR : X.R≠[] := by rw [E]; simp
  have H := h452Normalize33Vector X W NR L
  dsimp only at H ⊢
  rw [H]
  have Len : (h452Normalize33Age 0 (h452Normalize33Writes X.a X.b X.c X.d W).reverse).length=W.length := by
    simp only [canonAgeLen,List.length_reverse,canonWritesLen]
  rw [List.getElem?_append_right (by rw [Len]; omega),Len,Nat.add_sub_cancel_left,E]
  cases U with
  | nil => exact (N rfl).elim
  | cons h U =>
    change some (z-4*(4*h452Normalize33Reserve W.length)) = _
    rw [←Nat.mul_assoc]

#print axioms h452CanonicalThirdOldExact
end BB6.H452
