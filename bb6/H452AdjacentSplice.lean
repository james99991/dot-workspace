import H452AdjacentSpliceTrace
import H452CountedSplice

namespace BB6.H452.AdjacentSplice
open BB6.H452.Backward
open BB6.H452.CountedSplice (HalfPopulation halfPopExact)
set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Population of adjacent pairs of ones entirely within each half. -/
def HalfAdjacent (s : Cfg) (l r : Nat) : Prop :=
  ∃ ls rs : List Int, ls.Nodup ∧ rs.Nodup ∧ ls.length=l ∧ rs.length=r ∧
    (∀ i, i∈ls ↔ i+1<0 ∧ s.tape i=true ∧ s.tape (i+1)=true) ∧
    (∀ i, i∈rs ↔ 0≤i ∧ s.tape i=true ∧ s.tape (i+1)=true)

theorem halfAdjacentExact (p : ExactPat) (H : p.ones.Nodup) :
    HalfAdjacent (exactCfg p)
      (p.ones.filter fun i=>decide (i+1<0 ∧ i+1∈p.ones)).length
      (p.ones.filter fun i=>decide (0≤i ∧ i+1∈p.ones)).length := by
  refine ⟨_,_,H.filter _,H.filter _,rfl,rfl,?_,?_⟩
  · intro i
    simp [exactCfg,List.mem_filter,and_left_comm]
  · intro i
    simp [exactCfg,List.mem_filter,and_left_comm]

theorem originAPop : HalfPopulation (exactCfg originA) 20 14 :=
  halfPopExact originA (by decide)
theorem originBPop : HalfPopulation (exactCfg originB) 20 14 :=
  halfPopExact originB (by decide)
theorem originAAdj : HalfAdjacent (exactCfg originA) 9 6 :=
  halfAdjacentExact originA (by decide)
theorem originBAdj : HalfAdjacent (exactCfg originB) 11 8 :=
  halfAdjacentExact originB (by decide)

theorem originSharesWindow : SharesWindow 1 (exactCfg originA) (exactCfg originB) := by
  refine ⟨rfl,?_⟩
  intro i lo hi
  have E : i = -1 ∨ i=0 := by omega
  rcases E with rfl|rfl <;> decide

theorem adjacentSpliceHalts : HaltsAt 154 (splice (exactCfg originA) (exactCfg originB)) := by
  rw [←exactSplice_correct]
  exact exactReplayHalt (t:=stop) spliceReplay (by decide)

/-- Exact one-counts plus the parity of adjacent pairs still do
not justify independent recombination at the two-cell cut. -/
theorem no_safe_counted_adjacent_one_cell_splice
    (P : Cfg → Prop)
    (hb : P blank) (hc : forwardClosed P) (hs : noHaltAt P)
    (hj : ∀ s t l r u v u' v', P s → P t → SharesWindow 1 s t →
      HalfPopulation s l r → HalfPopulation t l r →
      HalfAdjacent s u v → HalfAdjacent t u' v' → u%2=u'%2 → v%2=v'%2 →
      P (splice s t)) : False := by
  have inv : ∀ s, Reach s → P s := by
    intro s hr
    induction hr with
    | initial => exact hb
    | next _ ht ih => exact hc _ _ ih ht
  exact safeInvariant_noHaltsAt hc hs
    (hj _ _ 20 14 9 6 11 8 (inv _ (exactReplayReach aReplay)) (inv _ (exactReplayReach bReplay))
      originSharesWindow originAPop originBPop originAAdj originBAdj (by decide) (by decide))
    adjacentSpliceHalts

#print axioms no_safe_counted_adjacent_one_cell_splice
end BB6.H452.AdjacentSplice
