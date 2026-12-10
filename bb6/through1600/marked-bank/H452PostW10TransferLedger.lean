import Init.Omega
namespace BB6.H452

/-- Aligned cumulative fee after the first expose-and-age move.
The first literal debit is charged once; later fees scale by four. -/
def postW10DepositFee (k : Nat) : Nat := 1+4*(4^k-1)

theorem h452PostW10DepositFeeStep (k : Nat) :
    postW10DepositFee (k+1)=postW10DepositFee k+12*4^k := by
  have P : 0<(4:Nat)^k := Nat.pow_pos (by decide)
  unfold postW10DepositFee
  rw [Nat.pow_succ]
  omega

/-- A deposit of physical width a-2 remains at least two after k
further growing transfers exactly when this bound holds. -/
theorem h452PostW10DepositPrepayIff (a k : Nat) :
    postW10DepositFee k+2≤a-2 ↔ 4^(k+1)+1≤a := by
  have P : 0<(4:Nat)^k := Nat.pow_pos (by decide)
  unfold postW10DepositFee
  rw [Nat.pow_succ]
  omega

def postW10TransferElapsed (r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => postW10TransferElapsed r k+(216*4^(r+k)-1)

theorem h452PostW10TransferClockClosed (r k : Nat) :
    postW10TransferElapsed r k+k+72*4^r=72*4^(r+k) := by
  induction k with
  | zero => simp [postW10TransferElapsed]
  | succ k ih =>
    have P : 0<(4:Nat)^(r+k) := Nat.pow_pos (by decide)
    simp only [postW10TransferElapsed,Nat.add_succ, Nat.pow_succ]
    omega

#print axioms h452PostW10DepositFeeStep
#print axioms h452PostW10DepositPrepayIff
#print axioms h452PostW10TransferClockClosed
end BB6.H452
