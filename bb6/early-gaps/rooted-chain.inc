section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance

private theorem earlyChainCast {n m : Nat} {s t : Config} (H : MacroAt n s)
    (ht : n=m) (hc : s=t) : MacroAt m t := ht ▸ hc ▸ H

/-- All six early gaps followed by the independently guarded 152-return
block, with exact time and tape equality checked between the blocks. -/
theorem blankH452Through390 :
    MacroAt dTwoOrdinary152ArithmeticP190.time dTwoOrdinary152ArithmeticP190.config := by
  have H1 := dTwoEarlyGap1 (earlyChainCast blankH452ThroughThin86 rfl (by decide +kernel))
  have H2 := dTwoEarlyGap2 (earlyChainCast H1 rfl (by decide +kernel))
  have H3 := dTwoEarlyGap3 (earlyChainCast H2 rfl (by decide +kernel))
  have H4 := dTwoEarlyGap4 (earlyChainCast H3 rfl (by decide +kernel))
  have H5 := dTwoEarlyGap5 (earlyChainCast H4 rfl (by decide +kernel))
  exact dTwoOrdinary152Arithmetic (earlyChainCast H5 (by decide +kernel) (by decide +kernel))

/-- The guarded continuation stops before the later thin-width return. -/
theorem blankH452Through646 :
    MacroAt dTwoBeforeThin648.time dTwoBeforeThin648.config :=
  dTwo390ToThin648Checked (earlyChainCast blankH452Through390 (by decide +kernel) (by decide +kernel))

#print axioms blankH452Through390
#print axioms blankH452Through646
end
