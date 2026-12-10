import F321ClockStrict
namespace BB6.F321

theorem f321BlankCounter200 : run 200 (1,1) = some (109378,2) := by decide +kernel

/-- All future reset anchors lie outside the finite 100,000 A0 sweep.
This does not say anything about their possible terminal descendants. -/
theorem f321NoSmallTotalAfter200 (n : Nat) (s : Nat × Nat)
    (H : run (200+n) (1,1) = some s) : 100004 < counterTotal s := by
  rw [run_add_exact,f321BlankCounter200] at H
  have K := counterTotalRunLower n (109378,2) s H
  have L : counterTotal (109378,2) = 109384 := rfl
  omega

#print axioms f321BlankCounter200
#print axioms f321NoSmallTotalAfter200
end BB6.F321
