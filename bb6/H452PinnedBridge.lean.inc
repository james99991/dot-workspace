/- Appended to the pinned original PriorGuarded.lean by the bridge audit.
   This section refers to the original literal table and step-soundness lemmas,
   not a second tape semantics. -/
namespace BusyBeaver.M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA.PriorGuarded

private theorem root_is_pinned_start : macroRoot = startCfg := rfl

private theorem macroReachValid {u : Config} (h : MacroReach u) : validState u = true := by
  induction h with
  | root => decide
  | next hreach hs ih =>
    exact (guarded_list_counter_step_sound _ _ ih hs).1

private theorem macroReachCanonical (u : Config) (h : MacroReach u) :
    validSideL u.L = true ∧ validSideR u.R = true := by
  have hv := macroReachValid h
  simp only [validState, Bool.and_eq_true] at hv
  exact hv.1

private theorem macroReachGuarded (u : Config) (h : MacroReach u) :
    accMode u.mode (dfaL u.L) (dfaR u.R) = true := by
  have hv := macroReachValid h
  simp only [validState, Bool.and_eq_true] at hv
  exact hv.2

private theorem macroReachPhysical {u : Config} (h : MacroReach u) :
    ReachesStar target_tm (init []) (evalListCounterCfg u) := by
  induction h with
  | root => exact ⟨1, by simpa only [root_is_pinned_start] using entry701⟩
  | next hreach hs ih =>
    obtain ⟨_,_,⟨hk, hmulti, _⟩,_⟩ := step_sound_core _ _ (macroReachValid hreach) hs
    exact ih.trans ⟨_, hmulti⟩

/-- Literal blank-tape halting is exactly reachability of one of these five
stack prefixes. Both directions use the actual pinned machine construction.
This statement deliberately does not assert which side is true. -/
theorem literalHaltIffReachableFive :
    IsHalt target_tm ↔ ∃ s, MacroReach s ∧ CEHazard s := by
  rw [← haltIffReachableFive macroReachCanonical macroReachGuarded]
  constructor
  · intro halts
    apply Classical.byContradiction
    intro noMacroStop
    have noStop : ∀ s, MacroReach s → stepMacro s ≠ none :=
      fun s hr hs => noMacroStop ⟨s,hr,hs⟩
    let Inv : Cfg (Fin 2) (Fin 6) → Prop :=
      fun c => ∃ s, MacroReach s ∧ evalListCounterCfg s = c
    have hn := BusyBeaver.Counter.does_not_halt_of_invariant (M := target_tm) (c_init := init []) Inv
      ⟨evalListCounterCfg macroRoot, macroReachPhysical MacroReach.root, macroRoot,
        MacroReach.root, rfl⟩ (by
        intro c hi
        obtain ⟨s,hr,rfl⟩ := hi
        cases hs : stepMacro s with
        | none => exact (noStop s hr hs).elim
        | some t =>
          obtain ⟨_,_,⟨hk,hmulti,_⟩,_⟩ :=
            step_sound_core s t (macroReachValid hr) hs
          exact ⟨evalListCounterCfg t, ⟨stepCost s, by omega, hmulti⟩, t, .next hr hs, rfl⟩)
    obtain ⟨c,hr,hh⟩ := halts
    have hh' := hn c hr
    cases he : step target_tm c <;> simp [he] at hh hh'
  · rintro ⟨s,hr,hs⟩
    obtain ⟨k,c,_,hm,hstop⟩ := step_halt s (macroReachValid hr) hs
    exact ⟨c,(macroReachPhysical hr).trans ⟨k,hm⟩,hstop⟩

#print axioms entry701
#print axioms guarded_list_counter_step_sound
#print axioms step_halt
#print axioms literalHaltIffReachableFive

end BusyBeaver.M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA.PriorGuarded
