import H452DigitExactIteration
import H452DigitPrefixEndpoint
namespace BB6.H452
set_option maxHeartbeats 1500000

theorem h452DigitLeftRunAppend (P S R : List Nat) (L : DigitLeftFrame) :
    digitLeftRun (P++S) R L = digitLeftRun S (digitBankRun P R) (digitLeftRun P R L) := by
  induction P generalizing R L with
  | nil => rfl
  | cons m P ih =>
    cases R with
    | nil => cases S <;> rfl
    | cons h R => exact ih _ _

/-- If the last paid digit is zero, the exit's second W width is even
in physical coordinates, regardless of earlier symbolic widths. -/
theorem h452DigitLastZeroLeft (P R : List Nat) (L : DigitLeftFrame)
    (N : P.length<R.length) :
    ∃ a b T, (digitLeftRun (P++[0]) R L).tape =
      (.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::T := by
  rw [h452DigitLeftRunAppend]
  let J := digitLeftRun P R L
  let V := digitBankRun P R
  have E : V.length = R.length-P.length := by
    change (digitBankRun P R).length=_
    rw [h452DigitPrefixEndpoint,clockSweep_length,List.length_drop]
  have F : V≠[] := by
    intro I
    rw [I] at E
    simp at E
    omega
  change ∃ a b T, (digitLeftRun [0] V J).tape = _
  cases W : V with
  | nil => exact (F W).elim
  | cons h V =>
      refine ⟨digitNewA 0 ((h-19)/2)+2,J.a+2,digitNewL 0 J.z J.tail,?_⟩
      simp only [digitLeftRun,DigitLeftFrame.shift,DigitLeftFrame.tape,digitNewZ]
      rw [show 2*(digitNewA 0 ((h-19)/2)+2)+3=2*digitNewA 0 ((h-19)/2)+7 by omega]
      congr 2 <;> omega
#print axioms h452DigitLeftRunAppend
#print axioms h452DigitLastZeroLeft
end BB6.H452
