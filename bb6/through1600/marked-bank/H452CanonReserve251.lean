import H452FifthCanonicalBudget
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem h452Normalize33LeftPaidToMono (q : Nat) {a b c d a' b' c' d' : Nat}
    (A:a≤a') (B:b≤b') (C:c≤c') (D:d≤d') {U V : List Nat}
    (L : H452RailLower U V) (G : h452Normalize33LeftPaidTo q a b c d U) :
    h452Normalize33LeftPaidTo q a' b' c' d' V := by
  induction L generalizing a b c d a' b' c' d' with
  | nil => exact True.intro
  | @cons u v U V O T ih =>
    obtain ⟨I,J,K,P,Q⟩ := G
    have Len := T.length
    exact ⟨by omega,by omega,by omega,by rw [←Len]; exact Nat.le_trans P (by omega),
      ih (by omega) C (by omega) O Q⟩

private def fee251 (n : Nat) :=
  h452Normalize33Reserve n+251*4^n

private theorem fee251Pred (n : Nat) : (fee251 (n+1)-12)/4=fee251 n := by
  have E : fee251 (n+1)=4*fee251 n+12 := by
    simp only [fee251,h452Normalize33Reserve,Nat.pow_succ,Nat.mul_assoc]
    have K : 251*(4:Nat)^n*4=4*251*4^n := by ac_rfl
    omega
  rw [E]
  simp

private def check251 (a b c d fee : Nat) : List Nat → Bool
  | [] => true
  | e::W => decide (6≤a ∧ 1≤b ∧ 1≤d ∧ fee≤2*a) &&
      check251 (b-1) c (d-1) e ((fee-12)/4) W

private theorem check251Sound (a b c d : Nat) (W : List Nat)
    (H : check251 a b c d (fee251 (W.length-1)) W = true) :
    h452Normalize33LeftPaidTo 251 a b c d W := by
  induction W generalizing a b c d with
  | nil => exact True.intro
  | cons e W ih =>
    simp only [List.length_cons,Nat.add_sub_cancel,check251,Bool.and_eq_true,decide_eq_true_eq] at H
    rcases H with ⟨⟨A,B,C,D⟩,E⟩
    refine ⟨A,B,C,D,ih _ _ _ _ ?_⟩
    cases W with
    | nil => rfl
    | cons h W =>
      simp only [List.length_cons,Nat.add_sub_cancel,fee251Pred] at *
      exact E

theorem h452FifthPreparedCanonicalLeft251 :
    h452Normalize33LeftPaidTo 251 fifthCanonicalBase.a fifthCanonicalBase.b
      fifthCanonicalBase.c fifthCanonicalBase.d fifthCanonicalLeft := by
  apply check251Sound
  decide +kernel

theorem h452FifthPreparedCanonicalRight251 :
    ClockBudget (h452Normalize33Reserve fifthCanonicalLeft.length+251*4^fifthCanonicalLeft.length)
      ((2*fifthCanonicalBase.p+13)::fifthCanonicalBase.R) := by
  apply checkClockBudgetAgedSound
  decide +kernel

theorem h452FifthPreparedCanonicalOutput251 :
    ClockBudget 1004 (h452Normalize33Result fifthCanonicalBase fifthCanonicalLeft).R := by
  exact (h452Normalize33GuardsAndEndBudget 251 fifthCanonicalBase fifthCanonicalLeft
    (by decide +kernel) h452FifthPreparedCanonicalRight251 h452FifthPreparedCanonicalLeft251).2.2

#print axioms h452Normalize33LeftPaidToMono
#print axioms h452FifthPreparedCanonicalLeft251
#print axioms h452FifthPreparedCanonicalRight251
#print axioms h452FifthPreparedCanonicalOutput251
end BB6.H452
