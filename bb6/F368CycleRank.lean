import Lean

/-!
Generic arithmetic used by the F368 normalization argument. The hypotheses
on the polynomial recurrence and suffix grammar are supplied by the
algebraic proof in F368-CYCLE-QUOTIENT.md, not by this module.
-/
namespace BB6.F368.Cycle

structure RankData where
  d : Nat
  inB : Bool
  v : Nat
  v_le_degree : v ≤ d

def RankData.localRank (x : RankData) : Nat :=
  (if x.inB then 0 else x.d+1) + (x.d-x.v)

def RankData.rank (x : RankData) : Nat := x.d*x.d+x.d+x.localRank

inductive PhaseShape (x y : RankData) : Prop
  | grow (hd : x.d < y.d)
  | escape (hd : x.d = y.d) (hx : x.inB = true) (hy : y.inB = false)
  | consume (hd : x.d = y.d) (hb : x.inB = y.inB) (hv : y.v < x.v)

theorem localRankBound (x : RankData) : x.localRank ≤ 2*x.d+1 := by
  unfold RankData.localRank
  split <;> omega

theorem phaseRankStrict {x y : RankData} (h : PhaseShape x y) :
    x.rank < y.rank := by
  rcases h with hg | ⟨hd,hx,hy⟩ | ⟨hd,hb,hv⟩
  · have H := Nat.add_le_add
      (Nat.mul_le_mul (show x.d+1 ≤ y.d by omega) (show x.d+1 ≤ y.d by omega))
      (show x.d+1 ≤ y.d by omega)
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at H
    have B := localRankBound x
    unfold RankData.rank
    omega
  · unfold RankData.rank RankData.localRank
    simp only [hx, hy, Bool.false_eq_true, ite_false, ite_true]
    have X := x.v_le_degree
    have Y := y.v_le_degree
    rw [hd]
    omega
  · unfold RankData.rank RankData.localRank
    have X := x.v_le_degree
    rw [hd, hb]
    omega

inductive Walk : Nat → RankData → RankData → Prop
  | nil (x : RankData) : Walk 0 x x
  | cons {x y z : RankData} {n : Nat} :
      PhaseShape x y → Walk n y z → Walk (n+1) x z

theorem walkRank {n : Nat} {x y : RankData} (h : Walk n x y) :
    x.rank+n ≤ y.rank := by
  induction h with
  | nil => simp
  | cons hs _ ih =>
    have H := phaseRankStrict hs
    omega

theorem noPositiveRankCycle {n : Nat} {x : RankData} (hn : 0<n) :
    ¬ Walk n x x := by
  intro h
  have H := walkRank h
  omega

section Budget
variable {α : Type} (next : α → Option α)

def applyN : Nat → α → Option α
  | 0, x => some x
  | k+1, x => (next x).bind (applyN k)

variable {ν : α → Nat} {N : Nat}

/-- A successful circuit consumes exactly N low bits of the discrepancy.
The guard hypothesis says that no other condition is needed for this
particular suffix circuit. -/
theorem applyN_exact
    (guard : ∀ x, N ≤ ν x ↔ ∃ y, next x = some y)
    (change : ∀ x y, next x = some y → ν y+N = ν x)
    (k : Nat) (x : α) :
    ((∃ y, applyN next k x = some y) ↔ k*N ≤ ν x) ∧
    (∀ y, applyN next k x = some y → ν y + k*N = ν x) := by
  induction k generalizing x with
  | zero =>
    simp [applyN]
  | succ k ih =>
    rw [Nat.succ_mul]
    by_cases h : N ≤ ν x
    · obtain ⟨z,hz⟩ := (guard x).mp h
      rw [applyN, hz]
      change ((∃ y, applyN next k z = some y) ↔ k * N + N ≤ ν x) ∧ (∀ y, applyN next k z = some y → ν y + (k * N + N) = ν x)
      obtain ⟨ha,hb⟩ := ih z
      have hc := change x z hz
      rw [ha]
      exact ⟨by omega, fun y hy => by have H := hb y hy; omega⟩
    · have hz : next x = none := by
        cases hh : next x with
        | none => rfl
        | some z => exact False.elim (h ((guard x).mpr ⟨z,hh⟩))
      rw [applyN,hz]
      simp [Option.bind]
      omega

/-- This is an exact exit count, not just a cap proved by replay. -/
theorem quotient_exit
    (guard : ∀ x, N ≤ ν x ↔ ∃ y, next x = some y)
    (change : ∀ x y, next x = some y → ν y+N = ν x)
    (hN : 0<N) (x : α) :
    ∃ y, applyN next (ν x/N) x = some y ∧ next y = none ∧ ν y = ν x%N := by
  obtain ⟨hex,hval⟩ := applyN_exact next guard change (ν x/N) x
  have hd := Nat.mod_add_div (ν x) N
  rw [Nat.mul_comm N] at hd
  obtain ⟨y,hy⟩ := hex.mpr (by omega)
  have he := hval y hy
  have hm := Nat.mod_lt (ν x) hN
  have hv : ν y = ν x%N := by omega
  have hn : next y = none := by
    cases h : next y with
    | none => rfl
    | some z =>
      have H := (guard y).mpr ⟨z,h⟩
      omega
  exact ⟨y,hy,hn,hv⟩

end Budget

#print axioms phaseRankStrict
#print axioms noPositiveRankCycle
#print axioms quotient_exit
end BB6.F368.Cycle
