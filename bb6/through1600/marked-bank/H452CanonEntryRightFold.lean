import H452CanonJoinBudget
import H452CanonJoinEntryConcrete
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem feedExact (e : Nat → Nat) (U : List Nat) :
    evalR e feedRight ++ corePack U = oddRelayFeed ((2*fifthCanonicalBase.p+13)::U) := by
  rfl

theorem entryR (e : Nat → Nat) :
    evalR e ContextPart5008Done.R = (h452Normalize33Frame (RX e) (WX e) [(.O,1)]).R := by
  rw [entryConcreteRight]
  have V (X Y : SR) : evalR e (X++Y)=evalR e X++evalR e Y := by simp [evalR,List.map_append]
  rw [V,packedCanonical]
  exact feedExact e (rightValues.map (fun r => r.1+bonus e r.2))

#print axioms entryR

end BB6.H452.Symbolic.CanonJoin
