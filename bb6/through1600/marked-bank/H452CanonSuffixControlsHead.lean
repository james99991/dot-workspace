import H452CanonBankOffset
namespace BB6.H452
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def canonLeftQuad (X : H452Normalize33Tape) :=
  (X.a,X.b,X.c,X.d)

theorem h452CanonResultAppend (X : H452Normalize33Tape) (A B : List Nat) :
    h452Normalize33Result X (A++B) = h452Normalize33Result (h452Normalize33Result X A) B := by
  induction A generalizing X with
  | nil => rfl
  | cons a A ih =>
    exact ih (h452Normalize33Advance X a)

private theorem canonWritesResultAppend (X : H452Normalize33Tape) (A B : List Nat) :
    h452Normalize33Writes X.a X.b X.c X.d (A++B) =
      h452Normalize33Writes X.a X.b X.c X.d A ++
      (let Y := h452Normalize33Result X A; h452Normalize33Writes Y.a Y.b Y.c Y.d B) := by
  induction A generalizing X with
  | nil => rfl
  | cons a A ih =>
    have H := ih (h452Normalize33Advance X a)
    simpa only [h452Normalize33Advance,h452Normalize33Writes,h452Normalize33Result,
      List.cons_append] using congrArg (fun T => (2*X.a+1)::T) H

private theorem canonLeftAdvanceEq (X Y : H452Normalize33Tape) (e : Nat)
    (Q : canonLeftQuad X=canonLeftQuad Y) :
    canonLeftQuad (h452Normalize33Advance X e)=canonLeftQuad (h452Normalize33Advance Y e) := by
  simp only [canonLeftQuad,Prod.mk.injEq] at Q ⊢
  simp [h452Normalize33Advance,Q.2.1,Q.2.2.1,Q.2.2.2]

private theorem canonLeftResultEq (X Y : H452Normalize33Tape) (A : List Nat)
    (Q : canonLeftQuad X=canonLeftQuad Y) :
    canonLeftQuad (h452Normalize33Result X A)=canonLeftQuad (h452Normalize33Result Y A) := by
  induction A generalizing X Y with
  | nil => exact Q
  | cons a A ih =>
    exact ih _ _ (canonLeftAdvanceEq X Y a Q)

private theorem canonLeftAfterFour (X : H452Normalize33Tape) (a b c d : Nat) :
    canonLeftQuad (h452Normalize33Result X [a,b,c,d]) = (a-2,b-1,c-1,d) := by
  simp only [canonLeftQuad,h452Normalize33Result,h452Normalize33Advance]
  rw [show a-1-1=a-2 by omega]

/-- Four common entries at the back erase all dependence of the final
left control on the earlier canonical input. -/
theorem h452CanonFinalLeftSame (X Y : H452Normalize33Tape) (A B T : List Nat) (a b c d : Nat) :
    let U := h452Normalize33Result X (A++[a,b,c,d]++T)
    let V := h452Normalize33Result Y (B++[a,b,c,d]++T)
    U.a=V.a ∧ U.b=V.b ∧ U.c=V.c ∧ U.d=V.d := by
  simp only [h452CanonResultAppend]
  have E := canonLeftResultEq
    (h452Normalize33Result (h452Normalize33Result X A) [a,b,c,d])
    (h452Normalize33Result (h452Normalize33Result Y B) [a,b,c,d]) T
    ((canonLeftAfterFour _ a b c d).trans (canonLeftAfterFour _ a b c d).symm)
  simpa only [canonLeftQuad,Prod.mk.injEq] using E

private theorem canonAgeTake (i k : Nat) (W : List Nat) :
    (h452Normalize33Age i W).take k = h452Normalize33Age i (W.take k) := by
  induction W generalizing i k with
  | nil => cases k <;> rfl
  | cons w W ih => cases k <;> simp only [List.take_zero,h452Normalize33Age,List.take_succ_cons,ih]

private theorem canonWritesLen (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length = W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

/-- Once a common four-word reset is followed by a common tail T,
the |T| youngest aged deposits (the head of the new bank) are equal;
earlier input differences do not affect this checked prefix. -/
theorem h452CanonFinalRightHeadSame (X Y : H452Normalize33Tape) (A B T : List Nat) (a b c d : Nat) :
    let U := h452Normalize33Writes X.a X.b X.c X.d (A++[a,b,c,d]++T)
    let V := h452Normalize33Writes Y.a Y.b Y.c Y.d (B++[a,b,c,d]++T)
    (h452Normalize33Age 0 U.reverse).take T.length =
      (h452Normalize33Age 0 V.reverse).take T.length := by
  dsimp only
  rw [canonWritesResultAppend X (A++[a,b,c,d]) T,canonWritesResultAppend Y (B++[a,b,c,d]) T]
  let X' := h452Normalize33Result X (A++[a,b,c,d])
  let Y' := h452Normalize33Result Y (B++[a,b,c,d])
  have E : X'.a=Y'.a ∧ X'.b=Y'.b ∧ X'.c=Y'.c ∧ X'.d=Y'.d := by
    simpa [X',Y',h452Normalize33Result] using h452CanonFinalLeftSame X Y A B [] a b c d
  change (h452Normalize33Age 0 ((h452Normalize33Writes X.a X.b X.c X.d (A++[a,b,c,d]))++
      h452Normalize33Writes X'.a X'.b X'.c X'.d T).reverse).take T.length =
    (h452Normalize33Age 0 ((h452Normalize33Writes Y.a Y.b Y.c Y.d (B++[a,b,c,d]))++
      h452Normalize33Writes Y'.a Y'.b Y'.c Y'.d T).reverse).take T.length
  rw [E.1,E.2.1,E.2.2.1,E.2.2.2]
  simp only [List.reverse_append,canonAgeTake]
  have Z : (h452Normalize33Writes Y'.a Y'.b Y'.c Y'.d T).reverse.length = T.length := by
    simp only [List.length_reverse,canonWritesLen]
  rw [←Z,List.take_left,List.take_left]

#print axioms h452CanonFinalLeftSame
#print axioms h452CanonFinalRightHeadSame
end BB6.H452
