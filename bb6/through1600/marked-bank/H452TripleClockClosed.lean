import H452TripleTallIteration
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- Finite repeated triple blocks weigh a geometric sum, not a
literal count of the prepared trace. This holds structurally for
any bank with enough entries; paid guards are a separate obligation. -/
theorem h452TripleBankClockClosed (k : Nat) (R : List Nat) (N : k<R.length) :
    tripleBankTime k R+11*k+72*4^(R.length-k)=72*4^R.length := by
  induction k generalizing R with
  | zero => simp [tripleBankTime]
  | succ k ih =>
    cases R with
    | nil => simp at N
    | cons h R =>
      have M : k<(clockSweep 48 R).length := by simp only [clockSweep_length,List.length_cons] at *; omega
      have A := ih (clockSweep 48 R) M
      rw [clockSweep_length] at A
      have B := coreCount_formula R.length
      simp only [tripleBankTime,List.length_cons,Nat.succ_sub_succ_eq_sub,Nat.pow_succ]
      omega

#print axioms h452TripleBankClockClosed
end BB6.H452
