import H452AutonomousOrdinary
namespace BB6.H452

/-- Exact ordinary-branch forecast on a large fresh donor: the
minimum inherited reserve and the first newly retired head are
the only limits. This concerns the checked branch, not halting. -/
theorem h452FreshOrdinaryIff (n : Nat) (p : DTwoArithmetic)
    (H : H452FreshDonorShape p) :
    (∃ r, dTwoCheckedOrdinaryRunWeak n p=some r) ↔
      n≤280 ∧ (∀ v ∈ dTwoReserveVector p.tailWidths, 14*n≤v) := by
  constructor
  · rintro ⟨r,R⟩
    refine ⟨h452FreshOrdinaryLimit n p r H R,?_⟩
    intro v V
    obtain ⟨i,I⟩ := List.getElem?_of_mem V
    exact h452FreshRetainedBound n p r H R i v I
  · induction n generalizing p with
    | zero =>
      intro _
      exact ⟨p,rfl⟩
    | succ n ih =>
      rintro ⟨L,Funds⟩
      have C : p.checkWeak=true :=
        (h452FreshDonorCheck p H).mpr (by
          intro v V
          have K := Funds v V
          omega)
      have N (v : Nat) (V : v ∈ dTwoReserveVector p.next.tailWidths) : 14*n≤v := by
        rw [h452FreshDonorQuotientNext p H C] at V
        rcases List.mem_cons.mp V with E | E
        · omega
        · obtain ⟨w,W,R⟩ := List.mem_map.mp E
          have K := Funds w W
          omega
      obtain ⟨r,R⟩ := ih p.next (h452FreshDonorShapeNext p H C) ⟨by omega,N⟩
      exact ⟨r,by simpa only [dTwoCheckedOrdinaryRunWeak,C,ite_true] using R⟩

/-- A general large repair output that can pay its first ordinary
return enters the fresh-quotient dynamics immediately. This
forecasts the entire subsequent ordinary span. -/
theorem h452PaidOrdinaryIff (n : Nat) (p : DTwoArithmetic)
    (L : 11≤p.tailWidths.length) (G : p.checkWeak=true) :
    (∃ r, dTwoCheckedOrdinaryRunWeak (n+1) p=some r) ↔
      n≤280 ∧ (∀ v ∈ dTwoReserveVector p.next.tailWidths, 14*n≤v) := by
  simp only [dTwoCheckedOrdinaryRunWeak,G,ite_true]
  exact h452FreshOrdinaryIff n p.next (h452PaidNextFreshShape p L G)

#print axioms h452PaidOrdinaryIff
#print axioms h452FreshOrdinaryIff
end BB6.H452
