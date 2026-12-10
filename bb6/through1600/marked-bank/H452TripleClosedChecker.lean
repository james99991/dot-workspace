import H452TripleClosedPrepay
namespace BB6.H452
set_option maxHeartbeats 1500000

def checkTripleClosedPlan (k d : Nat) : List Nat → Bool
  | [] => false
  | [w] => decide (w%2=1)
  | w::v::R => decide (w%2=1) && decide (tripleClosedFloor k d≤w) &&
      checkTripleClosedPlan k (d+1) (v::R)

theorem h452TripleClosedChecker (k d : Nat) (R : List Nat)
    (P : checkTripleClosedPlan k d R=true) : tripleClosedPlan k d R := by
  induction R generalizing d with
  | nil => simp [checkTripleClosedPlan] at P
  | cons w R ih =>
    cases R with
    | nil => simpa [checkTripleClosedPlan,tripleClosedPlan] using P
    | cons h R =>
      simp only [checkTripleClosedPlan,Bool.and_eq_true,decide_eq_true_eq] at P
      exact ⟨P.1.1,P.1.2,ih _ P.2⟩

theorem h452TriplePrepayChecker (k : Nat) (R : List Nat)
    (N : k<R.length) (P : checkTripleClosedPlan k 0 R=true) : tripleBankPaid k R :=
  h452TripleClosedPrepay k R N (h452TripleClosedChecker k 0 R P)

#print axioms h452TriplePrepayChecker
end BB6.H452
