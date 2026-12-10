import H452FifthCanonicalBudget
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private def fee732 (n : Nat) :=
  h452Normalize33Reserve n+732*4^n

private theorem fee732Pred (n : Nat) : (fee732 (n+1)-12)/4=fee732 n := by
  have E : fee732 (n+1)=4*fee732 n+12 := by
    simp only [fee732,h452Normalize33Reserve,Nat.pow_succ,Nat.mul_assoc]
    have K : 732*(4:Nat)^n*4=4*732*4^n := by ac_rfl
    omega
  rw [E]
  simp

private def check732 (a b c d fee : Nat) : List Nat → Bool
  | [] => true
  | e::W => decide (6≤a ∧ 1≤b ∧ 1≤d ∧ fee≤2*a) &&
      check732 (b-1) c (d-1) e ((fee-12)/4) W

private theorem check732Sound (a b c d : Nat) (W : List Nat)
    (H : check732 a b c d (fee732 (W.length-1)) W = true) :
    h452Normalize33LeftPaidTo 732 a b c d W := by
  induction W generalizing a b c d with
  | nil => exact True.intro
  | cons e W ih =>
    simp only [List.length_cons,Nat.add_sub_cancel,check732,Bool.and_eq_true,decide_eq_true_eq] at H
    rcases H with ⟨⟨A,B,C,D⟩,E⟩
    refine ⟨A,B,C,D,ih _ _ _ _ ?_⟩
    cases W with
    | nil => rfl
    | cons h W =>
      simp only [List.length_cons,Nat.add_sub_cancel,fee732Pred] at *
      exact E

theorem h452FifthPreparedCanonicalLeft732 :
    h452Normalize33LeftPaidTo 732 fifthCanonicalBase.a fifthCanonicalBase.b
      fifthCanonicalBase.c fifthCanonicalBase.d fifthCanonicalLeft := by
  apply check732Sound
  decide +kernel


#print axioms h452FifthPreparedCanonicalLeft732
end BB6.H452
