import H452CanonicalSymbolicTail
import H452CanonicalRootBulk
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def asc (s n : Nat) := (List.range' s n).map (fun i => rootedWidth i-1)
theorem ascApp (s m n : Nat) : asc s m ++ asc (s+m) n = asc s (m+n) := by
  unfold asc
  rw [←List.map_append,List.range'_append_1]

def deepR : List Rail :=
  ((List.range' 0 1129).map (fun i => (rootedWidth i-1,seedNames i))).reverse
def deepC : SL := symbolicStack deepR [(.W,1,[]),(.O,1,[])]


theorem deepBase : deepR.map Prod.fst = canonicalDeepValues.reverse.map (fun n => 2*n+1) := by
  calc
    _ = (((List.range' 0 1129).map (fun i => rootedWidth i-1))).reverse := by
      simp only [deepR,List.map_reverse,List.map_map,Function.comp_def]
    _ = _ := by rw [canonicalDeepValuesMatch,List.map_reverse]

#check deepBase
theorem deepOdd : ∀ r∈deepR, r.1%2=1 := by
  intro r H
  have E : r.1 ∈ deepR.map Prod.fst := List.mem_map_of_mem H
  rw [deepBase] at E
  obtain ⟨x,_,X⟩ := List.mem_map.mp E
  rw [←X]
  omega

theorem deepHalf : deepR.map (fun r => r.1/2) = canonicalDeepValues.reverse := by
  calc
    _ = (deepR.map Prod.fst).map (· / 2) := by simp [List.map_map,Function.comp_def]
    _ = _ := by
      rw [deepBase,List.map_map]
      have E : (fun x : Nat => (2*x+1)/2) = id := by funext x; simp; omega
      rw [show (· / 2) ∘ (fun n : Nat => 2*n+1) = id from E]
      simp

#check deepHalf
theorem railLowerRefl (U : List Nat) : H452RailLower U U := by
  induction U with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (Nat.le_refl _) ih

theorem railLowerAppend {U V X Y : List Nat}
    (A : H452RailLower U V) (B : H452RailLower X Y) : H452RailLower (U++X) (V++Y) := by
  induction A with
  | nil => exact B
  | cons H _ ih => exact .cons H ih

theorem packedCanonical (e : Nat → Nat) (R : List Rail) :
    evalR e (packRails R) = corePack (R.map (fun r => r.1+bonus e r.2)) := by
  induction R with
  | nil => rfl
  | cons r R ih =>
    obtain ⟨b,t⟩ := r
    simp only [packRails,evalR_O,evalR_W,List.map_cons,corePack,ih]



end BB6.H452.Symbolic.CanonJoin
