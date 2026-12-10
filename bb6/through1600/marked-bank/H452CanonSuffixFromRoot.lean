import H452Rooted2592SymbolicSeed
import H452CanonMeasuredFrame
namespace BB6.H452.Symbolic
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 8192
/-- The measured eleven-width suffix is not affected by the blank seed's
symbolic offsets. The last zero represents the terminal W2 word. -/
theorem h452FifthMeasuredRootSuffix :
    (((List.range' 0 10).map (fun i => (rootedWidth i-1,seedNames i))).reverse
      |>.map (fun r => (r.1/2,r.2))) =
      (fifthMeasuredSuffix.take 10).map (fun v => (v,[])) := by
  decide +kernel
#print axioms h452FifthMeasuredRootSuffix
end BB6.H452.Symbolic
