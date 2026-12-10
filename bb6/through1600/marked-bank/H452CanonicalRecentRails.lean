import H452CanonBankOffset

namespace BB6.H452
set_option maxHeartbeats 1500000

private theorem writesLen (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length=W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

private theorem ageLen (i : Nat) (W : List Nat) :
    (h452Normalize33Age i W).length=W.length := by
  induction W generalizing i with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Age,List.length_cons,ih]

private theorem ageDrop (W : List Nat) (a i : Nat) :
    (h452Normalize33Age a W).drop i = h452Normalize33Age (a+i) (W.drop i) := by
  induction i generalizing W a with
  | zero => simp
  | succ i ih =>
    cases W with
    | nil => rfl
    | cons h W =>
      simp only [h452Normalize33Age,List.drop_succ_cons,ih]
      congr 1
      omega

private theorem takeWrites (W : List Nat) (a b c d n : Nat) :
    (h452Normalize33Writes a b c d W).take n =
      h452Normalize33Writes a b c d (W.take n) := by
  induction n generalizing W a b c d with
  | zero => rfl
  | succ n ih =>
    cases W with
    | nil => rfl
    | cons h W =>
      simp only [h452Normalize33Writes,List.take_succ_cons,ih]

/-- At the far end of the new deposits, expose exactly the latest
digit inputs by evaluating only a short prefix of the old left
input. The old right bank is retained as a separate exact sweep. -/
theorem h452CanonicalRecentRails (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[]) (P : h452Normalize33LeftPaid X.a X.b X.c X.d W)
    (k : Nat) (K : k≤W.length) :
    let Y := h452Normalize33Result X W
    ((2*Y.p+13)::Y.R).drop k =
      h452Normalize33Age k (h452Normalize33Writes X.a X.b X.c X.d
        (W.take (W.length-k))).reverse ++
      clockSweep (h452Normalize33Reserve W.length) ((2*X.p+13)::X.R) := by
  dsimp only
  rw [h452Normalize33Vector X W N P]
  rw [List.drop_append_of_le_length (by simp only [ageLen,List.length_reverse,writesLen]; exact K)]
  rw [ageDrop,Nat.zero_add,List.drop_reverse,writesLen,takeWrites]

#print axioms h452CanonicalRecentRails
end BB6.H452
