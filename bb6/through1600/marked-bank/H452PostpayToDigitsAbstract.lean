import H452PostpayAbstractReach
import H452RootedFullDigits
import H452DigitExactIteration
import H452PostpayTripleEntry
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.all false

/-- Assemble the two literal moves and all 1,136 paid digits without
unfolding the particular blank-run bank or its enormous clock. -/
theorem h452PostpayToDigitsAbstract {n : Nat} (R V : List Nat)
    (E : clockSweep 524272 R=V) (N : V≠[])
    (B : digitBankPaid rootedFullDigits V)
    (H : MacroAt n (postpay363Exit R)) :
    ∃ k L, MacroAt k
      ⟨.mBR,(digitLeftRun rootedFullDigits V L).tape,oddRelayFeed (digitBankRun rootedFullDigits V)⟩ := by
  obtain ⟨a,z,L,A⟩ := h452PostpayToTriple V N (by simpa only [postpay363Exit,E] using H)
  let J : DigitLeftFrame := ⟨a,z,L⟩
  have P := h452DigitPaidExactIterate rootedFullDigits J V rootedFullDigitsBound B A
  exact ⟨_,J,P⟩

#print axioms h452PostpayToDigitsAbstract
end BB6.H452
