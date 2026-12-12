import H452CountedSpliceTrace

namespace BB6.H452.CountedSplice
open BB6.H452.Backward
set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Finite population of each half, with the scanned cell in the right half.
Nodup makes the counts independent of the enumeration used. -/
def HalfPopulation (s : Cfg) (l r : Nat) : Prop :=
  ∃ ls rs : List Int, ls.Nodup ∧ rs.Nodup ∧ ls.length=l ∧ rs.length=r ∧
    (∀ i, i∈ls ↔ i<0 ∧ s.tape i=true) ∧ (∀ i, i∈rs ↔ 0≤i ∧ s.tape i=true)

theorem halfPopExact (p : ExactPat) (H : p.ones.Nodup) :
    HalfPopulation (exactCfg p)
      (p.ones.filter fun i=>decide (i<0)).length (p.ones.filter fun i=>decide (0≤i)).length := by
  refine ⟨_,_,H.filter _,H.filter _,rfl,rfl,?_,?_⟩
  · intro i
    simp [exactCfg,List.mem_filter,and_comm]
  · intro i
    simp [exactCfg,List.mem_filter,and_comm]

theorem originAPop : HalfPopulation (exactCfg originA) 19 14 :=
  halfPopExact originA (by decide)
theorem originBPop : HalfPopulation (exactCfg originB) 19 14 :=
  halfPopExact originB (by decide)

theorem originSharesWindow : SharesWindow 1 (exactCfg originA) (exactCfg originB) := by
  refine ⟨rfl,?_⟩
  intro i lo hi
  have E : i = -1 ∨ i=0 := by omega
  rcases E with rfl|rfl <;> decide

theorem countedSpliceHalts : HaltsAt 157 (splice (exactCfg originA) (exactCfg originB)) := by
  rw [←exactSplice_correct]
  exact exactReplayHalt (t:=stop) spliceReplay (by decide)

theorem countedSpliceWitness :
    Reach (exactCfg originA) ∧ Reach (exactCfg originB) ∧
    HalfPopulation (exactCfg originA) 19 14 ∧ HalfPopulation (exactCfg originB) 19 14 ∧
    SharesWindow 1 (exactCfg originA) (exactCfg originB) ∧
    HaltsAt 157 (splice (exactCfg originA) (exactCfg originB)) :=
  ⟨exactReplayReach aReplay,exactReplayReach bReplay,originAPop,originBPop,
    originSharesWindow,countedSpliceHalts⟩

/-- Even exact half-populations cannot rescue independent splicing
conditioned on the state and the two cells closest to the cut. -/
theorem no_safe_counted_one_cell_splice
    (P : Cfg → Prop)
    (hb : P blank) (hc : forwardClosed P) (hs : noHaltAt P)
    (hj : ∀ s t l r, P s → P t → SharesWindow 1 s t →
      HalfPopulation s l r → HalfPopulation t l r → P (splice s t)) : False := by
  have inv : ∀ s, Reach s → P s := by
    intro s hr
    induction hr with
    | initial => exact hb
    | next _ ht ih => exact hc _ _ ih ht
  obtain ⟨A,B,C,D,E,F⟩ := countedSpliceWitness
  exact safeInvariant_noHaltsAt hc hs (hj _ _ 19 14 (inv _ A) (inv _ B) E C D) F

#print axioms countedSpliceWitness
#print axioms no_safe_counted_one_cell_splice
end BB6.H452.CountedSplice
