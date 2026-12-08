section
/-- The final short deposit is the penultimate input half-count.
The left anchor is the last one and is not deposited. -/
theorem h452ShortPenultimateTop (A : List Nat) (g u p : Nat) (ps R : List Nat)
    (E : p::ps=A++[g,u]) (N : R≠[]) :
    ∃ T, T≠[] ∧ (agedShortChainResult p ps R).2.1=(2*g+3)::T := by
  induction A generalizing p ps R with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at E
    obtain ⟨rfl,rfl⟩ := E
    refine ⟨clockSweep 2 R,?_,rfl⟩
    intro Z
    have L := clockSweep_length 2 R
    rw [Z] at L
    exact N (List.length_eq_zero_iff.mp L.symm)
  | cons a A ih =>
    simp only [List.cons_append,List.cons.injEq] at E
    obtain ⟨rfl,E⟩ := E
    cases C : ps with
    | nil => simp [C] at E
    | cons q qs =>
      rw [C] at E
      exact ih q qs (agedShortChainOne p R) E (by simp [agedShortChainOne])

theorem h452ShortPenultimateAfterTen (A : List Nat) (g u p : Nat) (ps R : List Nat)
    (E : p::ps=A++[g,u]) (N : R≠[]) (G : 21≤g) :
    35≤(clockSweep 10 (agedShortChainResult p ps R).2.1).head?.getD 0 := by
  obtain ⟨T,NT,Form⟩ := h452ShortPenultimateTop A g u p ps R E N
  rw [Form]
  cases T with
  | nil => exact (NT rfl).elim
  | cons t T =>
    change 35≤2*g+3-10
    omega
#print axioms h452ShortPenultimateTop
#print axioms h452ShortPenultimateAfterTen
end
