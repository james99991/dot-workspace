import H452CanonJoinBudget
import H452ContextPart5008
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem entryConcreteRight : ContextPart5008Done.R = feedRight ++ packRails rightValues := by decide +kernel
#print axioms entryConcreteRight
theorem entryConcreteLeft : ContextPart5008Done.L = headLeft ++
      (first11.foldr (fun d V => (.Z,1,[])::(.W,2*d+1,[])::V) [(.Z,1,[])]) := by decide +kernel
#print axioms entryConcreteLeft
end BB6.H452.Symbolic.CanonJoin
