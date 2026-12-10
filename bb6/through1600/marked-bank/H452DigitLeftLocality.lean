import H452DigitExactIteration

namespace BB6.H452
set_option maxHeartbeats 1500000

private theorem newLeftAppend (m z : Nat) (L T : List (TokL × Nat)) :
    digitNewL m z (L++T)=digitNewL m z L++T := by
  rcases m with _|_|_|m <;> rfl

private theorem newLeftGrowth (m z : Nat) (L : List (TokL × Nat)) :
    L.length+2≤(digitNewL m z L).length := by
  rcases m with _|_|_|m <;> simp [digitNewL] <;> omega

/-- Extending an unread left suffix cannot affect the linear digit
replay's finite output, and the extension remains at the bottom. -/
theorem h452DigitLinearAddTail (ms R : List Nat) (v : Nat)
    (L : DigitLeftFrame) (T : List (TokL × Nat)) :
    digitLeftRunLinear ms R v {L with tail := L.tail++T} =
      {digitLeftRunLinear ms R v L with tail := (digitLeftRunLinear ms R v L).tail++T} := by
  induction ms generalizing R v L with
  | nil => rfl
  | cons m ms ih =>
    cases R with
    | nil => rfl
    | cons h R =>
      simp only [digitLeftRunLinear]
      have E :
          ({L with tail:=L.tail++T} : DigitLeftFrame).shift m (h-16*v) =
          {L.shift m (h-16*v) with tail := (L.shift m (h-16*v)).tail++T} := by
        simp only [DigitLeftFrame.shift,newLeftAppend]
      rw [E]
      exact ih _ _ _

theorem h452DigitLinearTailGrowth (ms R : List Nat) (v : Nat) (L : DigitLeftFrame)
    (N : ms.length≤R.length) :
    L.tail.length+2*ms.length≤(digitLeftRunLinear ms R v L).tail.length := by
  induction ms generalizing R v L with
  | nil => simp [digitLeftRunLinear]
  | cons m ms ih =>
    cases R with
    | nil => simp at N
    | cons h R =>
      have B := ih R (4*v+m) (L.shift m (h-16*v)) (by simpa using N)
      have A := newLeftGrowth m L.z L.tail
      change L.tail.length+2≤(L.shift m (h-16*v)).tail.length at A
      simp only [digitLeftRunLinear,List.length_cons]
      omega

/-- Two promoted rails overwrite both numeric left registers. All
older dependence can then be moved into a suffix; 23 further paid
digits supply at least 46 new left tokens, enough to protect a
45-token observation. -/
theorem h452DigitLinearRecentPrefix
    (m p d q v : Nat) (ms R : List Nat) (L U : DigitLeftFrame)
    (N : ms.length≤R.length) (k : Nat) (K : k≤4+2*ms.length) :
    (digitLeftRunLinear (m::d::ms) (p::q::R) v L).tape.take k =
      (digitLeftRunLinear (m::d::ms) (p::q::R) v U).tape.take k := by
  let u := 4*v+m
  let V := (L.shift m (p-16*v)).shift d (q-16*u)
  let W := (U.shift m (p-16*v)).shift d (q-16*u)
  let F : DigitLeftFrame := ⟨V.a,V.z,[]⟩
  let X := digitLeftRunLinear ms R (4*u+d) F
  have E : V={F with tail:=V.tail} := by rfl
  have G : W={F with tail:=W.tail} := by rfl
  have XL : 4+2*ms.length≤X.tape.length := by
    have H := h452DigitLinearTailGrowth ms R (4*u+d) F N
    change 0+2*ms.length≤X.tail.length at H
    simp only [DigitLeftFrame.tape,List.length_cons]
    omega
  change (digitLeftRunLinear ms R (4*u+d) V).tape.take k =
    (digitLeftRunLinear ms R (4*u+d) W).tape.take k
  rw [E,G]
  have A : (digitLeftRunLinear ms R (4*u+d) {F with tail:=V.tail}).tape =
      X.tape++V.tail := by
    have H := h452DigitLinearAddTail ms R (4*u+d) F V.tail
    change digitLeftRunLinear ms R (4*u+d) {F with tail:=V.tail} = {X with tail:=X.tail++V.tail} at H
    rw [H]
    rfl
  have B : (digitLeftRunLinear ms R (4*u+d) {F with tail:=W.tail}).tape =
      X.tape++W.tail := by
    have H := h452DigitLinearAddTail ms R (4*u+d) F W.tail
    change digitLeftRunLinear ms R (4*u+d) {F with tail:=W.tail} = {X with tail:=X.tail++W.tail} at H
    rw [H]
    rfl
  rw [A,B,List.take_append_of_le_length (Nat.le_trans K XL),
    List.take_append_of_le_length (Nat.le_trans K XL)]

#print axioms h452DigitLinearRecentPrefix
end BB6.H452
