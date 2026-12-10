import H452DigitPrefixDebit
namespace BB6.H452
set_option maxHeartbeats 1500000

theorem h452DigitSweepDrop (d q : Nat) (R : List Nat) :
    (clockSweep q R).drop d = clockSweep (q*4^d) (R.drop d) := by
  induction d generalizing q R with
  | zero => simp
  | succ d ih =>
    cases R with
    | nil => rfl
    | cons w R =>
      cases R with
      | nil => simp [clockSweep]
      | cons a R =>
        simp only [clockSweep,List.drop_succ_cons]
        rw [ih,Nat.pow_succ]
        ac_rfl

/-- All surviving widths can be computed without materializing any
intermediate bank. Terminal credit is handled by clockSweep itself. -/
theorem h452DigitPrefixEndpoint (ms R : List Nat) :
    digitBankRun ms R = clockSweep (16*digitPrefixValue ms) (R.drop ms.length) := by
  induction ms generalizing R with
  | nil =>
    simp only [digitBankRun,digitPrefixValue,Nat.mul_zero,List.length_nil,List.drop_zero]
    induction R with
    | nil => rfl
    | cons w R ih =>
      cases R with
      | nil => rfl
      | cons a R =>
        change w::a::R = w::clockSweep 0 (a::R)
        exact congrArg (List.cons w) ih
  | cons m ms ih =>
    cases R with
    | nil => rfl
    | cons w R =>
      simp only [digitBankRun,digitPrefixValue,List.length_cons,List.drop_succ_cons]
      rw [ih,h452DigitSweepDrop,clockSweep_add,Nat.mul_add]
      ac_rfl

#print axioms h452DigitPrefixEndpoint
end BB6.H452
