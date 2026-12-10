import H452CanonSuffixFromRoot
import H452CanonicalSymbolicTail
namespace BB6.H452.Symbolic
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem h452FifthMeasuredRootSuffixEval (e : Nat → Nat) :
    (((List.range' 0 10).map (fun i => (rootedWidth i-1,seedNames i))).reverse
      |>.map (canonicalRail e)) ++ [0] = fifthMeasuredSuffix := by
    have H := congrArg (List.map (fun p : Nat × List Nat => p.1 + bonus e p.2 / 2))
      h452FifthMeasuredRootSuffix
    simp only [List.map_map,Function.comp_def,bonus_nil,Nat.zero_div,Nat.add_zero] at H
    change List.map (canonicalRail e) _ = _ at H
    rw [H]
    decide +kernel
#print axioms h452FifthMeasuredRootSuffixEval
end BB6.H452.Symbolic
