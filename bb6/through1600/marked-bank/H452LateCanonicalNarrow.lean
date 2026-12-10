import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000
/-- No new ordinary transfer is needed at the last left width:
the canonical local theorem accepts d=0 and the O2 tail exactly. -/
theorem h452LateCanonicalNarrow33 {n : Nat} (a b c p : Nat) (R : List Nat)
    (N : R≠[]) (B : ClockBudget 48 R)
    (H : MacroAt n
      ⟨.mBR,[(.O,2),(.W,2*a+4),(.Z,0),(.W,2*b+3),(.O,0),(.W,2*c+2),(.Z,1),(.W,1),(.O,1)],
        oddRelayFeed ((2*p+13)::R)⟩) :
    MacroAt (n+(216*4^R.length-1))
      ⟨.mBR,[(.O,2),(.W,2*b+2),(.Z,0),(.W,2*c+3),(.O,0),(.W,0),(.O,1)],
        oddRelayFeed ((2*a+1)::(2*p+1)::clockSweep 48 R)⟩ := by
  have V := bH452NormalizeTallShort33 a b c 0 p R [(.O,1)] N B H
  have C := h452Normalize33OneTime R.length
  have E : coreCount R.length+shortCount (R.length+1)+31=216*4^R.length-1 := by
    rw [Nat.pow_succ] at C
    omega
  have E' : n+coreCount R.length+shortCount (R.length+1)+31=n+(216*4^R.length-1) := by omega
  rw [E'] at V
  exact V

#print axioms h452LateCanonicalNarrow33
end BB6.H452
