import H452TriplePrepayBase
import H452TriplePrepayPlusFour
import H452TripleClockClosed
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def triplePreparedEntry (R : List Nat) : Config :=
  ⟨.mBR,[(.O,2),(.W,418867561),(.O,1),(.W,7149306),(.Z,0),(.W,0),(.Z,0),(.O,0)],
    oddRelayFeed R⟩

/-- This covers the measured phase at either prepared bank, conditional
on reaching the exact input. It makes no blank-tape reachability claim. -/
theorem h452PreparedAdvance776 {n : Nat} (R : List Nat)
    (P : R=triplePreparedBase ∨ R=triplePreparedPlusFour)
    (H : MacroAt n (triplePreparedEntry R)) :
    ∃ a z L, MacroAt (n+tripleBankTime 776 R)
      ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,z+4)::L,
        oddRelayFeed (tripleBankRun 776 R)⟩ ∧
      tripleBankTime 776 R+11*776+72*4^(R.length-776)=72*4^R.length := by
  have B : tripleBankPaid 776 R := by
    rcases P with rfl|rfl
    · exact h452TriplePreparedBase776
    · exact h452TriplePreparedPlusFour776
  have Len : 776<R.length := by
    rcases P with rfl|rfl <;> decide +kernel
  obtain ⟨a,z,L,F⟩ := h452TriplePaidIterate 776 209433777 7149302
    [(.Z,0),(.W,0),(.Z,0),(.O,0)] R B H
  exact ⟨a,z,L,F,h452TripleBankClockClosed 776 R Len⟩

#print axioms h452PreparedAdvance776
end BB6.H452
