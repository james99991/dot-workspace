import H452CanonW10LeanReach

namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.all false

def rootedDigitTape (e : Nat → Nat) (J : DigitLeftFrame) : List (TokL × Nat) :=
  (digitLeftRun rootedFullDigits (rootedDigitInput e) J).tape

def rootedDigitTailBank (e : Nat → Nat) : List Nat :=
  digitBankRun rootedFullDigits (rootedDigitInput e)

def rootedW10Output (a b c : Nat) (L : List (TokL × Nat)) (S : List Nat) : Config :=
  ⟨.mBR,(.O,2)::(.W,2*c+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+1)::
                (.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,oddRelayFeed (clockSweep 128 S)⟩

private theorem scheduleLastZeroFrame : rootedFullDigits = rootedFullDigits.take 1135 ++ [0] := by
  decide +kernel

/-- Preserve the actual digit bank and left-tape dependence at the
W10 checkpoint, rather than existentially forgetting the exposed frame. -/
theorem blankH452ReachW10ExactFrame :
    ∃ n e J a b c L S,
      rootedDigitTape e J = (.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::L ∧
      rootedDigitTailBank e = 9::(2*c+33)::S ∧
      ClockBudget 128 S ∧ MacroAt n (rootedW10Output a b c L S) := by
  obtain ⟨n,e,J,H⟩ := blankH452ReachDigits86915
  have Len : (rootedFullDigits.take 1135).length<(rootedDigitInput e).length := by
    rw [List.length_take,rootedFullDigitsLength,rootedDigitInputLength]
    decide
  obtain ⟨a,b,L,LL⟩ := h452DigitLastZeroLeft (rootedFullDigits.take 1135) (rootedDigitInput e) J Len
  rw [←scheduleLastZeroFrame] at LL
  obtain ⟨c,S,RR,BR⟩ := rootedDigitEndpointW10Guard e
  change rootedDigitTape e J = _ at LL
  change rootedDigitTailBank e = _ at RR
  change MacroAt n ⟨.mBR,rootedDigitTape e J,oddRelayFeed (rootedDigitTailBank e)⟩ at H
  rw [LL,RR] at H
  exact ⟨_,e,J,a,b,c,L,S,LL,RR,BR,h452W10Exit a b c L S BR H⟩

#print axioms blankH452ReachW10ExactFrame
end BB6.H452.Symbolic.CanonJoin
