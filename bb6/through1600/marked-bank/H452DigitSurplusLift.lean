import H452CanonBankOffset
import H452DigitExactIteration
import H452DigitPrefixEndpoint
namespace BB6.H452
set_option maxHeartbeats 1500000

theorem h452DigitSurplusLength {U V : List Nat} (O : H452RailEvenOffset U V) :
    U.length=V.length := by
  induction O with
  | nil => rfl
  | cons _ I => simp only [List.length_cons,I]

theorem h452DigitSurplusDrop (k : Nat) {U V : List Nat} (O : H452RailEvenOffset U V) :
    H452RailEvenOffset (U.drop k) (V.drop k) := by
  induction k generalizing U V with
  | zero => exact O
  | succ k ih =>
    cases O with
    | nil => exact .nil
    | cons O => exact ih O

/-- All payments for a fixed choice of digits survive arbitrary
nonnegative even additions to individual stored widths. -/
theorem h452DigitPaidEvenOffset (ms : List Nat) {U V : List Nat}
    (O : H452RailEvenOffset U V) (P : digitBankPaid ms U) : digitBankPaid ms V := by
  induction ms generalizing U V with
  | nil => exact True.intro
  | cons m ms ih =>
    cases O with
    | nil => exact P
    | @cons x k U V T =>
      obtain ⟨⟨b,E⟩,B,S⟩ := P
      exact ⟨⟨b+k,by omega⟩,h452ClockBudgetEvenOffset (16*m) T B,
        ih (h452ClockSweepEvenOffset (16*m) T B) S⟩

/-- The selected sequence's time reads only the length of the bank. -/
theorem h452DigitClockEqOfLength (ms U V : List Nat) (L : U.length=V.length) :
    digitBankTime ms U=digitBankTime ms V := by
  induction ms generalizing U V with
  | nil => rfl
  | cons m ms ih =>
    cases U with
    | nil =>
      cases V with
      | nil => rfl
      | cons h V => contradiction
    | cons x U =>
      cases V with
      | nil => contradiction
      | cons y V =>
        have E : U.length=V.length := by simpa only [List.length_cons,Nat.succ.injEq] using L
        have F : (clockSweep (16*m) U).length=(clockSweep (16*m) V).length := by
          simp only [clockSweep_length,E]
        simp only [digitBankTime,digitBlockTime,E,ih _ _ F]

/-- The entire final right bank is independent of every width that
is dropped while consuming this particular fixed digit schedule. -/
theorem h452DigitEndpointEqOfDrop (ms U V : List Nat)
    (T : U.drop ms.length=V.drop ms.length) : digitBankRun ms U=digitBankRun ms V := by
  rw [h452DigitPrefixEndpoint,h452DigitPrefixEndpoint,T]

/-- Lift a prepared fixed plan to a symbolic bank without equating
the widths already consumed. The left tape is allowed to change
with the actual promoted widths. -/
theorem h452DigitExactLift {n : Nat} (ms U V : List Nat) (X : DigitLeftFrame)
    (M : ∀ m ∈ ms,m≤3) (O : H452RailEvenOffset U V)
    (P : digitBankPaid ms U) (T : U.drop ms.length=V.drop ms.length)
    (H : MacroAt n ⟨.mBR,X.tape,oddRelayFeed V⟩) :
    MacroAt (n+digitBankTime ms U) ⟨.mBR,(digitLeftRun ms V X).tape,oddRelayFeed (digitBankRun ms U)⟩ := by
  have E := h452DigitPaidExactIterate ms X V M (h452DigitPaidEvenOffset ms O P) H
  rw [←h452DigitClockEqOfLength ms U V (h452DigitSurplusLength O),
    ←h452DigitEndpointEqOfDrop ms U V T] at E
  exact E

#print axioms h452DigitPaidEvenOffset
#print axioms h452DigitClockEqOfLength
#print axioms h452DigitEndpointEqOfDrop
#print axioms h452DigitExactLift
end BB6.H452
