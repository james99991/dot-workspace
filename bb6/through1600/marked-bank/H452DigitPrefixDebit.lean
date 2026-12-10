import H452DigitClosedPrepay
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- Big-endian numeral, with one base-four place per list element. -/
def digitPrefixValue : List Nat → Nat
  | [] => 0
  | m::ms => m*4^ms.length + digitPrefixValue ms

/-- A prefix of the payment stream costs its base-four value times the
depth correction. The remaining suffix contributes independently. -/
theorem h452DigitPrefixDebit (p s : List Nat) (d : Nat) :
    digitClosedFloor (p++s) (p.length+d) =
      16*digitPrefixValue p*4^d + digitClosedFloor s d := by
  induction p with
  | nil => simp [digitPrefixValue]
  | cons m p ih =>
    rw [List.cons_append,List.length_cons,show p.length+1+d=(p.length+d)+1 by omega]
    simp only [digitClosedFloor,digitPrefixValue]
    rw [ih,Nat.pow_add,Nat.mul_add,Nat.add_mul]
    ac_rfl

theorem h452DigitHeadPrefix (p : List Nat) (m : Nat) (s : List Nat) :
    digitClosedFloor (p++m::s) p.length = 16*digitPrefixValue p+19 := by
  simpa [digitClosedFloor] using h452DigitPrefixDebit p (m::s) 0

theorem h452DigitRemainingPrefix (p : List Nat) (d : Nat) :
    digitClosedFloor p (p.length+d) = 16*digitPrefixValue p*4^d+1 := by
  simpa [digitClosedFloor] using h452DigitPrefixDebit p [] d

#print axioms h452DigitPrefixDebit
end BB6.H452
