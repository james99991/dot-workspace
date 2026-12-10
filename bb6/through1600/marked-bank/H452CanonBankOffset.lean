import H452Normalize33Monotone
namespace BB6.H452
set_option maxHeartbeats 1000000

theorem h452RailOffsetAppend {U V X Y : List Nat}
    (A : H452RailEvenOffset U V) (B : H452RailEvenOffset X Y) :
    H452RailEvenOffset (U++X) (V++Y) := by
  induction A with
  | nil => exact B
  | cons _ ih => exact .cons ih

theorem h452RailOffsetReverse {U V : List Nat}
    (A : H452RailEvenOffset U V) : H452RailEvenOffset U.reverse V.reverse := by
  induction A with
  | nil => exact .nil
  | cons _ ih =>
    simp only [List.reverse_cons]
    exact h452RailOffsetAppend ih (.cons .nil)

theorem h452ClockSweepEvenOffset (fee : Nat) {U V : List Nat}
    (L : H452RailEvenOffset U V) (B : ClockBudget fee U) :
    H452RailEvenOffset (clockSweep fee U) (clockSweep fee V) := by
  induction L generalizing fee with
  | nil => exact .nil
  | @cons x k U V T ih =>
    cases T with
    | nil =>
      change H452RailEvenOffset [x+fee] [x+2*k+fee]
      rw [show x+2*k+fee=x+fee+2*k by omega]
      exact .cons .nil
    | @cons y v U V T =>
      obtain ⟨O,P,Q⟩ := B
      change H452RailEvenOffset ((x-fee)::clockSweep (4*fee) (y::U))
        (((x+2*k)-fee)::clockSweep (4*fee) ((y+2*v)::V))
      rw [show x+2*k-fee=x-fee+2*k by omega]
      exact .cons (ih (4*fee) Q)

theorem h452CanonicalWritesEvenOffset {a b c d a' b' c' d' : Nat}
    (A : a≤a') (B : b≤b') (C : c≤c') (D : d≤d') {U V : List Nat}
    (L : H452RailLower U V) :
    H452RailEvenOffset (h452Normalize33Writes a b c d U)
      (h452Normalize33Writes a' b' c' d' V) := by
  induction L generalizing a b c d a' b' c' d' with
  | nil => exact .nil
  | @cons u v U V O T ih =>
    simp only [h452Normalize33Writes]
    have K : 2*a'+1=2*a+1+2*(a'-a) := by omega
    rw [K]
    exact .cons (ih (by omega) C (by omega) O)

theorem h452CanonicalAgeEvenOffset (i : Nat) {U V : List Nat}
    (L : H452RailEvenOffset U V)
    (Pay : ∀ j (I : j<U.length), h452Normalize33Reserve (i+j) ≤ U[j]) :
    H452RailEvenOffset (h452Normalize33Age i U) (h452Normalize33Age i V) := by
  induction L generalizing i with
  | nil => exact .nil
  | @cons u k U V T ih =>
    have H := Pay 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at H
    simp only [h452Normalize33Age]
    rw [show u+2*k-h452Normalize33Reserve i=u-h452Normalize33Reserve i+2*k by omega]
    apply H452RailEvenOffset.cons
    apply ih
    intro j I
    have Q := Pay (j+1) (by simp [I])
    have E : i+(j+1)=i+1+j := by omega
    simpa only [List.getElem_cons_succ,E] using Q

private theorem h452CanonWritesLength (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length=W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

theorem h452CanonicalReadyPaysAge {a b c d : Nat} {W : List Nat}
    (B : h452Normalize33LeftPaid a b c d W) :
    ∀ (i : Nat) (I : i<(h452Normalize33Writes a b c d W).reverse.length),
      h452Normalize33Reserve i ≤ (h452Normalize33Writes a b c d W).reverse[i] := by
  induction W generalizing a b c d with
  | nil => intro i I; simp [h452Normalize33Writes] at I
  | cons e W ih =>
    obtain ⟨A,B,C,D,G⟩ := B
    intro i I
    let V := (h452Normalize33Writes (b-1) c (d-1) e W).reverse
    have Leg : V.length=W.length := by simp [V,h452CanonWritesLength]
    change i<( ( (2*a+1)::h452Normalize33Writes (b-1) c (d-1) e W).reverse).length at I
    rw [List.reverse_cons] at I
    change i<(V++[2*a+1]).length at I
    change h452Normalize33Reserve i ≤ (( (2*a+1)::h452Normalize33Writes (b-1) c (d-1) e W).reverse)[i]
    simp only [List.reverse_cons]
    change h452Normalize33Reserve i ≤ (V++[2*a+1])[i]
    by_cases J : i<V.length
    · rw [List.getElem_append_left J]
      exact ih G i J
    · rw [List.getElem_append_right (by omega)]
      have E : i=W.length := by simp [Leg] at I J; omega
      simp only [E,Leg,Nat.sub_self,List.getElem_cons_zero]
      exact Nat.le_succ_of_le D

/-- Smaller canonical payment ledgers give valid lower output ledgers.
All added slack is even and survives exact charging, in corresponding rails. -/
theorem h452CanonicalOutputEvenOffset (X Y : H452Normalize33Tape) (W V : List Nat)
    (NX : X.R≠[]) (NY : Y.R≠[])
    (A : X.a≤Y.a) (B : X.b≤Y.b) (C : X.c≤Y.c) (D : X.d≤Y.d)
    (L : H452RailLower W V)
    (R : H452RailEvenOffset ((2*X.p+13)::X.R) ((2*Y.p+13)::Y.R))
    (LP : h452Normalize33LeftPaid X.a X.b X.c X.d W)
    (RP : ClockBudget (h452Normalize33Reserve W.length) ((2*X.p+13)::X.R)) :
    let U := h452Normalize33Result X W
    let Z := h452Normalize33Result Y V
    H452RailEvenOffset ((2*U.p+13)::U.R) ((2*Z.p+13)::Z.R) := by
  have LY := h452Normalize33LeftPaidMono A B C D L LP
  have O1 := h452Normalize33Vector X W NX LP
  have O2 := h452Normalize33Vector Y V NY LY
  dsimp only at O1 O2 ⊢
  rw [O1,O2,←L.length]
  apply h452RailOffsetAppend
  · apply h452CanonicalAgeEvenOffset 0
    · exact h452RailOffsetReverse (h452CanonicalWritesEvenOffset A B C D L)
    · simpa only [Nat.zero_add] using h452CanonicalReadyPaysAge LP
  · exact h452ClockSweepEvenOffset _ R RP

#print axioms h452CanonicalReadyPaysAge
#print axioms h452CanonicalOutputEvenOffset
#print axioms h452ClockSweepEvenOffset
#print axioms h452CanonicalWritesEvenOffset
#print axioms h452CanonicalAgeEvenOffset
end BB6.H452
