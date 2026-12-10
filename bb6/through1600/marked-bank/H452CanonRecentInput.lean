import H452CanonJoinBudget

namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def recentTagged : List Rail :=
  ((List.range' 1117 12).map (fun i => (rootedWidth i-1,seedNames i))).reverse

def recentCanonicalInput (e : Nat → Nat) : List Nat :=
  first11 ++ recentTagged.map (canonicalRail e)

/-- Only 12 formula-based widths beside the first 11 explicit
constants contribute to the last 23 aged reverse deposits. -/
theorem rootedRecentCanonicalInput (e : Nat → Nat) :
    (WX e).take 23 = recentCanonicalInput e := by
  let T := (((List.range' 0 1117).map
    (fun i => (rootedWidth i-1,seedNames i))).reverse.map (canonicalRail e))
  have J : first11.length=11 := by rfl
  have K : (recentCanonicalInput e).length=23 := by
    simp only [recentCanonicalInput,recentTagged,List.length_append,List.length_reverse,
      List.length_map,List.length_range',J]
  have E : WX e=recentCanonicalInput e++(T++[0]) := by
    have split : List.range' 0 1129 = List.range' 0 1117 ++ List.range' 1117 12 :=
      (List.range'_append_1 (s:=0) (m:=1117) (n:=12)).symm
    unfold WX recentCanonicalInput deepR recentTagged T
    rw [split,List.map_append,List.reverse_append,List.map_append]
    simp only [List.append_assoc]
  rw [E,←K,List.take_append_length]

#print axioms rootedRecentCanonicalInput
end BB6.H452.Symbolic.CanonJoin
