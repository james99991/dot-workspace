import H452CanonDigitLeanReach
import H452CanonDigitEndpointGuard
import H452DigitLastZero
import H452W10Exit
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.all false

private theorem scheduleLastZero : rootedFullDigits = rootedFullDigits.take 1135 ++ [0] := by
  decide +kernel

/-- Blank-rooted execution through the guarded W10 exit. The local
clock theorems remain exact; this wrapper only asserts reachability. -/
theorem blankH452ReachW10Exit86963 :
    ∃ n a b c L S,
      MacroAt n ⟨.mBR,(.O,2)::(.W,2*c+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+1)::
                (.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,oddRelayFeed (clockSweep 128 S)⟩ := by
  obtain ⟨n,e,J,H⟩ := blankH452ReachDigits86915
  have Len : (rootedFullDigits.take 1135).length<(rootedDigitInput e).length := by
    rw [List.length_take,rootedFullDigitsLength,rootedDigitInputLength]
    decide
  obtain ⟨a,b,L,LL⟩ := h452DigitLastZeroLeft (rootedFullDigits.take 1135) (rootedDigitInput e) J Len
  rw [←scheduleLastZero] at LL
  obtain ⟨c,S,RR,BR⟩ := rootedDigitEndpointW10Guard e
  change digitBankRun rootedFullDigits (rootedDigitInput e) = _ at RR
  rw [LL,RR] at H
  exact ⟨_,a,b,c,L,S,h452W10Exit a b c L S BR H⟩

#print axioms blankH452ReachW10Exit86963
end BB6.H452.Symbolic.CanonJoin
