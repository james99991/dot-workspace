import H452DigitPrefixDebit
namespace BB6.H452
set_option maxHeartbeats 1500000

def digitConnectorTime (m : Nat) : Nat :=
  match m with | 0 => 7 | 1 => 14 | 2 => 39 | _ => 46

theorem digitBlockTimeSplit (m : Nat) (R : List Nat) :
    digitBlockTime m R = m*coreCount R.length + digitConnectorTime m := by
  rfl

def digitLiteralTime : List Nat → Nat
  | [] => 0
  | m::ms => digitConnectorTime m + digitLiteralTime ms

/-- The clock is a weighted numeral plus the literal connector times.
The added correction avoids signed subtraction in the induction. -/
theorem h452DigitPrefixClock (ms R : List Nat) (N : ms.length ≤ R.length) :
    digitBankTime ms R + 19*ms.sum =
      72*digitPrefixValue ms * 4^(R.length-ms.length) + digitLiteralTime ms := by
  induction ms generalizing R with
  | nil => simp [digitBankTime,digitPrefixValue,digitLiteralTime]
  | cons m ms ih =>
    cases R with
    | nil => simp at N
    | cons h R =>
      have M : ms.length ≤ R.length := by simpa using N
      have A := ih (clockSweep (16*m) R) (by simpa using M)
      rw [clockSweep_length] at A
      have E : 4^R.length = (4:Nat)^ms.length*4^(R.length-ms.length) := by
        rw [←Nat.pow_add,Nat.add_sub_of_le M]
      have B := congrArg (fun x : Nat => m*x) (coreCount_formula R.length)
      simp only [Nat.mul_add,E] at B
      have C : m * (72 * (4^ms.length * 4^(R.length-ms.length))) =
          72 * (m*4^ms.length) * 4^(R.length-ms.length) := by ac_rfl
      rw [C,show m*19=19*m by ac_rfl] at B
      simp only [digitBankTime,digitBlockTimeSplit,digitLiteralTime,List.sum_cons,List.length_cons,
        Nat.succ_sub_succ_eq_sub,digitPrefixValue,Nat.mul_add,Nat.add_mul]
      omega

#print axioms h452DigitPrefixClock
end BB6.H452
