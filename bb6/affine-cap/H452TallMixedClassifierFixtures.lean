import H452TallMixedFullPath
import H452TallNominalEndpoints

namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096

/-- Kernel cross-checks both exits, the earliest tie, and a fully paid branch. -/
theorem h452TallClassifierSmallFixtures :
    h452TallChoosePath ⟨0,9,129,[7,17,1],[]⟩=(false,[1]) ∧
    h452TallChoosePath ⟨0,9,129,[7,9,1],[]⟩=(false,[0,2]) ∧
    h452TallChoosePath ⟨0,0,9,[17,1],[]⟩=(true,[3,3]) ∧
    h452TallChoosePath ⟨0,0,3,[1],[]⟩=(false,[]) ∧
    h452TallChoosePath ⟨0,0,1,[],[]⟩=(true,[]) := by
  decide +kernel

/-- The selected path agrees exactly with the previously checked 817-child
prepared path. Decision here only computes the one-pass classifier. -/
theorem h452TallClassifierNominal817 :
    h452TallChoosePath tallBatch0to32Source=(false,List.replicate 812 3 ++ [0,0,3,2,2]) := by
  decide +kernel

#print axioms h452TallClassifierSmallFixtures
#print axioms h452TallClassifierNominal817
end BB6.H452
