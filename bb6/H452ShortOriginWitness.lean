import H452Backward
import H452DeepOrigin111

namespace BB6.H452.ShortOriginWitness
open BB6.H452.Backward
open BB6.H452.DeepGate.Origin.L111
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def witness : ExactPat := ⟨.C,[-2,-3,-4,-5,-9,-10,-12,-13,-15,-16,-18]⟩

theorem witnessClock : exactTicks 235 ⟨.A,[]⟩ = some witness := by decide
theorem witnessReach : Reach (exactCfg witness) := exactReplayReach witnessClock

theorem witnessIsShortOrigin : patternHolds cShort (exactCfg witness) := by
  refine ⟨rfl,?_⟩
  intro pt H
  simp only [cShort,List.mem_cons,List.mem_nil_iff,or_false] at H
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem witnessRightBlank : ∀ i > 0, (exactCfg witness).tape i = false := by
  intro i hi
  change decide (i ∈ witness.ones)=false
  apply decide_eq_false
  intro H
  have P : witness.ones.all (fun j => decide (j ≤ 0))=true := by decide
  have N := of_decide_eq_true (List.all_eq_true.mp P _ H)
  omega

theorem authenticShortOrigin :
    ∃ s, Reach s ∧ patternHolds cShort s ∧ ∀ i > 0, s.tape i=false :=
  ⟨exactCfg witness,witnessReach,witnessIsShortOrigin,witnessRightBlank⟩

#print axioms authenticShortOrigin
end BB6.H452.ShortOriginWitness
