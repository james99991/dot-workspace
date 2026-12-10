import H452DigitPrefixEndpoint

namespace BB6.H452
set_option maxHeartbeats 1500000

/-- An exposed prefix whose last element is still nonterminal receives
debits only. The terminal deposit is not inspected. -/
def nonterminalDebit (fee : Nat) : List Nat → List Nat
  | [] => []
  | h::R => (h-fee)::nonterminalDebit (4*fee) R

theorem h452ClockSweepExposedPrefix (fee k : Nat) (R : List Nat)
    (N : k<R.length) :
    (clockSweep fee R).take k = nonterminalDebit fee (R.take k) := by
  induction k generalizing R fee with
  | zero => rfl
  | succ k ih =>
    cases R with
    | nil => simp at N
    | cons h R =>
      cases R with
      | nil => simp at N
      | cons g R =>
        simp only [clockSweep,List.take_succ_cons,nonterminalDebit]
        rw [ih (4*fee) (g::R) (by simpa using N)]

theorem h452ClockSweepExposedPrefixConcat (fee : Nat) (P R : List Nat) (N : R≠[]) :
    (clockSweep fee (P++R)).take P.length = nonterminalDebit fee P := by
  have H : 0<R.length := List.length_pos_iff.mpr N
  rw [h452ClockSweepExposedPrefix fee P.length (P++R) (by simp; omega),List.take_append_length]

#print axioms h452ClockSweepExposedPrefix
end BB6.H452
