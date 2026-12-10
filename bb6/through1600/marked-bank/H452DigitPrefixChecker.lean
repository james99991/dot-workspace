import H452DigitPrefixDebit
namespace BB6.H452
set_option maxHeartbeats 1500000

theorem h452DigitPrefixSnoc (p : List Nat) (m : Nat) :
    digitPrefixValue (p++[m]) = 4*digitPrefixValue p+m := by
  induction p with
  | nil => simp [digitPrefixValue]
  | cons a p ih =>
    simp only [List.cons_append,digitPrefixValue,List.length_append,List.length_cons,
      List.length_nil,Nat.zero_add,Nat.pow_succ,ih,Nat.mul_add]
    ac_rfl

/-- Single pass through the bank. While the schedule is nonempty,
append a digit to the consumed prefix. Afterwards, shift that
same prefix a place for each remaining depth. -/
def checkDigitPrefix (ms : List Nat) (v : Nat) : List Nat → Bool
  | [] => false
  | [w] => decide (w%2=1)
  | w::a::R =>
    match ms with
    | [] => decide (w%2=1) && decide (16*v+1≤w) && checkDigitPrefix [] (4*v) (a::R)
    | m::ms => decide (w%2=1) && decide (16*v+19≤w) &&
         checkDigitPrefix ms (4*v+m) (a::R)

theorem h452DigitCheckTail (p : List Nat) (R : List Nat) (d : Nat)
    (H : checkDigitPrefix [] (digitPrefixValue p*4^d) R=true) :
    digitClosedPlan p (p.length+d) R := by
  induction R generalizing d with
  | nil => simp [checkDigitPrefix] at H
  | cons w R ih =>
    cases R with
    | nil => simpa [checkDigitPrefix,digitClosedPlan] using H
    | cons a R =>
      simp only [checkDigitPrefix,Bool.and_eq_true,decide_eq_true_eq] at H
      refine ⟨H.1.1,?_,?_⟩
      · rw [h452DigitRemainingPrefix,Nat.mul_assoc]
        exact H.1.2
      · rw [show p.length+d+1=p.length+(d+1) by omega]
        apply ih
        rw [show digitPrefixValue p*4^(d+1)=4*(digitPrefixValue p*4^d) by
           rw [Nat.pow_succ]; ac_rfl]
        exact H.2

theorem h452DigitCheckPrefix (ms p R : List Nat)
    (H : checkDigitPrefix ms (digitPrefixValue p) R=true) :
    digitClosedPlan (p++ms) p.length R := by
  induction R generalizing ms p with
  | nil => simp [checkDigitPrefix] at H
  | cons w R ih =>
    cases R with
    | nil => simpa [checkDigitPrefix,digitClosedPlan] using H
    | cons a R =>
      cases ms with
      | nil =>
        simpa using h452DigitCheckTail p (w::a::R) 0 (by simpa using H)
      | cons m ms =>
        simp only [checkDigitPrefix,Bool.and_eq_true,decide_eq_true_eq] at H
        refine ⟨H.1.1,?_,?_⟩
        · rw [h452DigitHeadPrefix]; exact H.1.2
        · have V := ih ms (p++[m]) (by rw [h452DigitPrefixSnoc]; exact H.2)
          simpa using V

theorem h452DigitPrefixChecker (ms R : List Nat)
    (N : ms.length<R.length) (P : checkDigitPrefix ms 0 R=true) :
    digitBankPaid ms R :=
  h452DigitClosedPrepay ms R N (by simpa using h452DigitCheckPrefix ms [] R P)

#print axioms h452DigitPrefixChecker
end BB6.H452
