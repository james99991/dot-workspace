import H452PostW10SmallExitLiteral
import ShallowD2Core
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- The narrow W1 left rail diverts the prepared third reversal into
E. This is a safe finite return to the donor, not a halting verdict. -/
theorem h452PostW10SmallExit {n : Nat} (a b : Nat)
    (L : List (TokL × Nat))
    (H0 : MacroAt n
      ⟨.mBR,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*b+1)::L,[(.W,6)]⟩) :
    MacroAt (n+80)
      ⟨.mEL,(.O,2)::(.W,2*b)::L,[(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,9)]⟩ := by
  have H1 := h452PostW10SmallExitLiteral0 a b L H0
  have H2 := bBuriedFloorTallCore (2*a+2) 5 [] ((.Z,0)::(.W,1)::(.O,0)::(.W,2*b)::L : List (TokL × Nat))
    (by change 5%2=1; decide : ClockBudget 4 [5]) H1
  exact h452PostW10SmallExitLiteral1 a b L H2

#print axioms h452PostW10SmallExit
end BB6.H452
