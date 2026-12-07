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

/-- The guarded original has no reachable long or zero-headed C-left
configuration, nor a B double-zero write into an O-headed left side. -/
theorem pinnedReachableCLeft (s : Config) (h : MacroReach s)
    (hm : s.mode = .mCL) : ¬ ZeroLeft s.L ∧ ¬ ThreeOrMore s.L :=
  ⟨cNoZeroLeftFromRoot s h macroReachCanonical macroReachGuarded hm,
    cNoLongLeftFromRoot s h macroReachCanonical macroReachGuarded hm⟩

theorem pinnedNoBadBZeroWrite (s : Config) (h : MacroReach s) : ¬ BadBZeroWrite s :=
  root_not_bad_b_zero_write s h macroReachCanonical macroReachGuarded

/-- Exact literal criterion on the pinned original blank tape. The entire
remaining proof target is a single left-stack language at entry to an E sweep. -/
theorem literalHaltIffReachableCSweep :
    IsHalt target_tm ↔ ∃ s, MacroReach s ∧ CSweepHazard s := by
  exact (literalHaltIffReachableFive.trans
    (haltIffReachableFive macroReachCanonical macroReachGuarded).symm).trans
      (haltIffReachableCSweep macroReachCanonical macroReachGuarded)

/-- Exact, root-scoped characterization of a first pair obstruction. -/
theorem pinnedPairBirth :
    (∃ s, MacroReach s ∧ HasPairObstruction s.L) ↔ (∃ s, MacroReach s ∧ EPairBirth s) :=
  reachablePairIffBirth macroReachCanonical macroReachGuarded

/-- Exact root characterization of a Z/W1/odd-O factor anywhere on the left. -/
theorem pinnedWordBirth :
    (∃ s, MacroReach s ∧ HasZeroWord s.L) ↔ (∃ s, MacroReach s ∧ EWordBirth s) :=
  reachableZeroWordIffBirth macroReachCanonical macroReachGuarded

/-- A halt needs a birth sweep in addition to the exact terminal sweep.
This gives a sufficient nonhalting proof target, not a verdict. -/
theorem literalHaltImpliesCSweepBirth (h : IsHalt target_tm) :
    ∃ s, MacroReach s ∧ CSweepBirth s :=
  haltImpliesReachableCSweepBirth macroReachCanonical macroReachGuarded
    ((haltIffReachableFive macroReachCanonical macroReachGuarded).mpr
      (literalHaltIffReachableFive.mp h))

#print axioms pinnedPairBirth
#print axioms pinnedWordBirth
#print axioms literalHaltImpliesCSweepBirth

/-- Exact guarded source of every failure of the short A/F restriction. -/
theorem pinnedShortAFIffNoCSweepObstruction :
    (∀ s, MacroReach s → (s.mode = .mAR ∨ s.mode = .mFL) → ShortLeftHead s) ↔
      ¬ ∃ s, MacroReach s ∧ CSweepShortObstruction s :=
  shortAFIffNoCSweepObstruction macroReachCanonical macroReachGuarded

/-- At the first possible exceptional endpoint, the joint right invariant
still holds because only earlier indices are tested. -/
theorem pinnedRightLanguageBeforeObstruction {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) : RightLanguage s :=
  rightLanguageBeforeObstruction h macroReachCanonical macroReachGuarded ho

/-- A sufficient (not yet discharged) condition on the original blank machine. -/
theorem literalNonhaltOfNoWideBirth
    (h : ¬ ∃ s, MacroReach s ∧ (EPairBirth s ∨ EWideWordBirth s)) :
    ¬ IsHalt target_tm := by
  intro hh
  have hm := (haltIffReachableFive macroReachCanonical macroReachGuarded).mpr
    (literalHaltIffReachableFive.mp hh)
  exact (nonhaltAndRightLanguageOfNoWideBirth macroReachCanonical macroReachGuarded h).1 hm

#print axioms pinnedShortAFIffNoCSweepObstruction
#print axioms pinnedRightLanguageBeforeObstruction
#print axioms literalNonhaltOfNoWideBirth

/-- The guarded original entry and macro orbit in the short-F word proof. -/
theorem pinnedShortFWordOneOddNeedsEarlierEvenOrThree {n : Nat} {s t : Config}
    (h : MacroAt n s) (hs : stepMacro s = some t)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (he : ∀ i < n, ∀ u, MacroAt i u → u.mode = .mEL →
      ∀ a L, u.L = a::L → ¬ HasWordRunMatch OneOddSelector L)
    (hm : s.mode = .mFL)
    (hscope : ∀ a b L, s.L = a::b::L → ¬ HasWordRunMatch OneOddSelector L)
    (hfound : HasWordRunMatch OneOddSelector t.L) :
    ∃ i < n, ∃ u, MacroAt i u ∧ (EWordThreeSource u ∨
      (u.mode = .mEL ∧ (∃ L, WordTwoOdd L ∧ (u.L = (.Z,1)::L ∨ u.L = (.O,0)::(.Z,1)::L)))) :=
  shortFWordOneOddNeedsEarlierEvenOrThree h hs macroReachCanonical macroReachGuarded
    ho hpair hword he hm hscope hfound

#print axioms pinnedShortFWordOneOddNeedsEarlierEvenOrThree

theorem pinnedLongZeroWordBirthIff (P : Nat → Nat → Prop) :
    (∃ s, MacroReach s ∧ HasLongZeroWord P s.L) ↔
      (∃ u, MacroReach u ∧ LongZeroWordBirthFor P u) :=
  longZeroWordBirthIff macroReachCanonical macroReachGuarded

#print axioms pinnedLongZeroWordBirthIff

theorem pinnedEvenWordGrowthIffFrontier :
    (∃ s, MacroReach s ∧ HasLongZeroWord EvenOddRuns s.L) ↔
      (∃ u, MacroReach u ∧ (ABothOddSweep u ∨ CSweepTo EEvenWordGrowth u)) :=
  evenWordGrowthIffFrontier macroReachCanonical macroReachGuarded

theorem pinnedShortFWordOneOddNeedsEarlierFrontier {n : Nat} {s t : Config}
    (h : MacroAt n s) (hs : stepMacro s = some t)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (he : ∀ i < n, ∀ u, MacroAt i u → u.mode = .mEL →
      ∀ a L, u.L = a::L → ¬ HasWordRunMatch OneOddSelector L)
    (hm : s.mode = .mFL)
    (hscope : ∀ a b L, s.L = a::b::L → ¬ HasWordRunMatch OneOddSelector L)
    (hfound : HasWordRunMatch OneOddSelector t.L) :
    ∃ i < n, ∃ u, MacroAt i u ∧
      (ABothOddSweep u ∨ CSweepTo EEvenWordGrowth u ∨ CSweepTo EThreeOddPayload u) :=
  shortFWordOneOddNeedsEarlierFrontier h hs macroReachCanonical macroReachGuarded
    ho hpair hword he hm hscope hfound

#print axioms pinnedEvenWordGrowthIffFrontier
#print axioms pinnedShortFWordOneOddNeedsEarlierFrontier

theorem pinnedBothOddInThreeIff {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore (n+3)) :
    (∃ t, MacroAt (n+3) t ∧ ABothOddSweep t) ↔
      (ABuildsBothOddSweep s ∨ CBuildsBothOddSweep s) :=
  bothOddInThreeIff h macroReachCanonical macroReachGuarded ho

theorem pinnedEvenWordGrowthNeedsThreeStepFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) (hf : HasLongZeroWord EvenOddRuns s.L) :
    ∃ i u, i<n ∧ MacroAt i u ∧
      (ABuildsBothOddSweep u ∨ CBuildsBothOddSweep u ∨ CSweepTo EEvenWordGrowth u) :=
  evenWordGrowthNeedsThreeStepFrontier h macroReachCanonical macroReachGuarded ho hf

#print axioms pinnedBothOddInThreeIff
#print axioms pinnedEvenWordGrowthNeedsThreeStepFrontier

theorem pinnedABuildsBothOddFromBOrE {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABuildsBothOddSweep s) :
    ∃ i t, i+1=n ∧ MacroAt i t ∧ stepMacro t = some s ∧ (t.mode = .mBR ∨ t.mode = .mEL) :=
  aBuildsBothOddFromBOrE h ha macroReachCanonical macroReachGuarded

#print axioms pinnedABuildsBothOddFromBOrE

theorem pinnedAPreparatoryEarlierTransportOrE {n : Nat} {s : Config}
    (h : MacroAt n s) (ha : ABuildsBothOddSweep s) (ho : NoAShortObstructionBefore n) :
    ∃ i t, MacroAt i t ∧ ((i+1=n ∧ EBeforeAPreparesBothOdd t) ∨
      (i+3=n ∧ ∃ d v R, d%2=0 ∧ PairWordTransportSource d v R t)) :=
  aPreparatoryEarlierTransportOrE h ha macroReachCanonical macroReachGuarded ho

#print axioms pinnedAPreparatoryEarlierTransportOrE

theorem pinnedAPreparatoryEarlierOddBOrE {n : Nat} {s : Config} (h : MacroAt n s) (ha : ABuildsBothOddSweep s)
    (ho : NoAShortObstructionBefore n) :
    ∃ i t, MacroAt i t ∧ ((i+1=n ∧ EBeforeAPreparesBothOdd t) ∨ (i+3=n ∧
      (CriticalBPairSource t ∧ OddOTop t.L))) := by
  obtain ⟨i,t,ht,hb | he⟩ :=
    aPreparatoryEarlierCriticalBOrE h ha macroReachCanonical macroReachGuarded ho
  · exact ⟨i,t,ht,Or.inl hb⟩
  · obtain ⟨hi,hc⟩ := he
    have hoi : NoAShortObstructionBefore i := fun j hj u hu => ho j (by omega) u hu
    exact ⟨i,t,ht,Or.inr ⟨hi,hc,criticalBPairSourceHasOddOneHead ht hc
      macroReachCanonical macroReachGuarded hoi⟩⟩

#print axioms pinnedAPreparatoryEarlierOddBOrE

theorem pinnedNoAlternatingBClock {n m : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) : ¬ AlternatingBClock m s :=
  noAlternatingBClock h macroReachCanonical macroReachGuarded ho

theorem pinnedShortFWordOneOddNeedsEarlierC {n : Nat} {s t : Config}
    (h : MacroAt n s) (hs : stepMacro s = some t)
    (ho : NoAShortObstructionBefore n)
    (hpair : ∀ i < n, ∀ u, MacroAt i u → ¬ HasPairObstruction u.L)
    (hword : ∀ i < n, ∀ u, MacroAt i u → ¬ HasWideZeroWord u.L)
    (he : ∀ i < n, ∀ u, MacroAt i u → u.mode = .mEL →
      ∀ a L, u.L = a::L → ¬ HasWordRunMatch OneOddSelector L)
    (hm : s.mode = .mFL)
    (hscope : ∀ a b L, s.L = a::b::L → ¬ HasWordRunMatch OneOddSelector L)
    (hfound : HasWordRunMatch OneOddSelector t.L) :
    ∃ i u, i<n ∧ MacroAt i u ∧ CWordSupportFrontier u :=
  shortFWordOneOddNeedsEarlierC h hs macroReachCanonical macroReachGuarded
    ho hpair hword he hm hscope hfound

#print axioms pinnedNoAlternatingBClock
#print axioms pinnedShortFWordOneOddNeedsEarlierC

theorem pinnedOddWordScopeBeforeCWordFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier) :
    OddWordScope s :=
  oddWordScopeBeforeCWordFrontier h macroReachCanonical macroReachGuarded ho hpair hwide hC

theorem pinnedOddEWordBirthNeedsEarlierCFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (he : EWordBirth s) :
    ∃ i u, i<n ∧ MacroAt i u ∧ CWordSupportFrontier u :=
  oddEWordBirthNeedsEarlierCFrontier h macroReachCanonical macroReachGuarded ho hpair hwide he

#print axioms pinnedOddWordScopeBeforeCWordFrontier
#print axioms pinnedOddEWordBirthNeedsEarlierCFrontier

theorem pinnedCZeroBeforePreparatoryNeedsARoute {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) (hC : CZBeforePreparatory s) :
    ∃ i t, i<n ∧ MacroAt i t ∧ ∃ w L, (w>0 ∨ ¬OddOTop L) ∧ ZeroLeadingARoute ((.Z,1)::(.W,w)::L) t :=
  cZeroBeforePreparatoryNeedsARoute h macroReachCanonical macroReachGuarded ho hC

#print axioms pinnedCZeroBeforePreparatoryNeedsARoute

theorem pinnedZeroLeadingThroughBOddNeedsEarlierCSweep {n : Nat} {s : Config}
    (h : MacroAt n s) (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mAR) (t b : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=1)
    (hl : s.L=(.O,0)::(.Z,0)::(.O,0)::tailWL t Q) (hr : s.R=(.O,0)::(.Z,0)::(.W,b)::R) :
    ∃ i u, i<n ∧ MacroAt i u ∧ CSweepTo (ZeroThroughBOddPayload Q) u :=
  zeroLeadingThroughBOddNeedsEarlierCSweep h macroReachCanonical macroReachGuarded ho hpair hm t b Q R ht hl hr

theorem pinnedOddEWordBirthNeedsRefinedFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (he : EWordBirth s) :
    ∃ i u, i<n ∧ MacroAt i u ∧ RefinedWordSupportFrontier u :=
  oddEWordBirthNeedsRefinedFrontier h macroReachCanonical macroReachGuarded ho hpair hwide he

#print axioms pinnedZeroLeadingThroughBOddNeedsEarlierCSweep
#print axioms pinnedOddEWordBirthNeedsRefinedFrontier

theorem pinnedASelfSweepRouteNeedsWordInput {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mAR) (t hW b w : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::tailWL t ((.Z,1)::(.W,w)::Q))
    (hr : s.R=(.W,hW)::(.Z,0)::(.W,b)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ WordSelfRouteInput t hW b w Q R p :=
  aSelfSweepRouteNeedsWordInput h macroReachCanonical macroReachGuarded hm t hW b w Q R hl hr

#print axioms pinnedASelfSweepRouteNeedsWordInput

theorem pinnedOddDoubleNeedsEarlierBirth {n : Nat} {s : Config} (h : MacroAt n s)
    (hf : HasOddDouble s.L) :
    ∃ i < n, ∃ t, MacroAt i t ∧ OddDoubleBirth t :=
  oddDoubleNeedsEarlierBirth h macroReachCanonical macroReachGuarded hf

theorem pinnedZeroLeadingThroughBOddNeedsDoubleBirth {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mAR) (t b w : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=1)
    (hl : s.L=(.O,0)::(.Z,0)::(.O,0)::tailWL t ((.Z,1)::(.W,w)::Q))
    (hr : s.R=(.O,0)::(.Z,0)::(.W,b)::R) :
    ∃ i u, i+5<n ∧ MacroAt i u ∧ OddDoubleBirth u :=
  zeroLeadingThroughBOddNeedsDoubleBirth h macroReachCanonical macroReachGuarded ho hpair hm t b w Q R ht hl hr

#print axioms pinnedOddDoubleNeedsEarlierBirth
#print axioms pinnedZeroLeadingThroughBOddNeedsDoubleBirth

theorem pinnedNakedDoubleNeedsEarlierBirth {n : Nat} {s : Config} (h : MacroAt n s)
    (hf : HasNakedDouble s.L) :
    ∃ i < n, ∃ t, MacroAt i t ∧ NakedDoubleBirth t :=
  nakedDoubleNeedsEarlierBirth h macroReachCanonical macroReachGuarded hf

theorem pinnedOddDoubleNeedsEarlierNakedBirth {n : Nat} {s : Config} (h : MacroAt n s)
    (hf : HasOddDouble s.L) :
    ∃ i u, i+1<n ∧ MacroAt i u ∧ NakedDoubleBirth u :=
  oddDoubleNeedsEarlierNakedBirth h macroReachCanonical macroReachGuarded hf

#print axioms pinnedNakedDoubleNeedsEarlierBirth
#print axioms pinnedOddDoubleNeedsEarlierNakedBirth

theorem pinnedNakedDoubleNeedsSweepFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) (hf : HasNakedDouble s.L) :
    ∃ i u, i<n ∧ MacroAt i u ∧ NakedSweepFrontier u :=
  nakedDoubleNeedsSweepFrontier h macroReachCanonical macroReachGuarded ho hf

theorem pinnedOddDoubleNeedsNakedSweepFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) (hf : HasOddDouble s.L) :
    ∃ i u, i+1<n ∧ MacroAt i u ∧ NakedSweepFrontier u :=
  oddDoubleNeedsNakedSweepFrontier h macroReachCanonical macroReachGuarded ho hf

#print axioms pinnedNakedDoubleNeedsSweepFrontier
#print axioms pinnedOddDoubleNeedsNakedSweepFrontier

theorem pinnedANakedClockNeedsBE {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mAR) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.W,d)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ ANakedClockInput t b d L R p :=
  aNakedClockNeedsBE h macroReachCanonical macroReachGuarded hm t b d L R hl hr

theorem pinnedBNakedClockNeedsAOddWord {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mBR) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.W,t)::(.Z,1)::(.W,b)::L) (hr : s.R=(.O,0)::(.Z,0)::(.W,d)::R) :
    ∃ i p a j, i+1=n ∧ MacroAt i p ∧ p.mode=.mAR ∧
      p.L=(.O,0)::tailWL a ((.Z,1)::(.W,b)::L) ∧ p.R=(.W,j)::(.Z,0)::(.W,d)::R ∧
      j%2=0 ∧ t+1=a+(j+1) :=
  bNakedClockNeedsAOddWord h macroReachCanonical macroReachGuarded hm t b d L R hl hr

theorem pinnedENakedClockNeedsSmallStrip {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mEL) (hW : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat))
    (hsmall : hW≤1) (hl : s.L=(.O,1)::Q) (hr : s.R=(.W,hW)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ ESmallClockInput hW Q R p :=
  eNakedClockNeedsSmallStrip h macroReachCanonical macroReachGuarded hm hW Q R hsmall hl hr

theorem pinnedENakedClockNoResetNeedsC {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mEL) (hW : Nat) (Q : List (TokL × Nat)) (R : List (TokR × Nat))
    (hsmall : hW≤1) (hz : ¬ZeroRight R) (hl : s.L=(.O,1)::Q) (hr : s.R=(.W,hW)::R) :
    hW=1 ∧ ∃ i p, i+2=n ∧ MacroAt i p ∧ p.mode=.mCL ∧
      p.L=(.O,1)::(.W,0)::(.O,1)::Q ∧ pushZ1R (pushOR 1 p.R)=(.W,0)::R :=
  eNakedClockNoResetNeedsC h macroReachCanonical macroReachGuarded hm hW Q R hsmall hz hl hr

#print axioms pinnedANakedClockNeedsBE
#print axioms pinnedBNakedClockNeedsAOddWord
#print axioms pinnedENakedClockNeedsSmallStrip
#print axioms pinnedENakedClockNoResetNeedsC

theorem pinnedANakedWTwoClockNeedsOddSweepOrC {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mAR) (t b j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,0)::(.Z,0)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.W,1)::(.O,j)::R) :
    ∃ i p d, i+d=n ∧ MacroAt i p ∧ ANakedWTwoClockPrior t b j L R d p :=
  aNakedWTwoClockNeedsOddSweepOrC h macroReachCanonical macroReachGuarded hm t b j L R ht hl hr

#print axioms pinnedANakedWTwoClockNeedsOddSweepOrC

theorem pinnedCNoResetClockNeedsBWord {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::L) (hr : s.R=(.O,k+1)::R) :
    ∃ i p w S, i+1=n ∧ MacroAt i p ∧ p.mode=.mBR ∧ p.L=(.O,1)::L ∧ p.R=(.W,w)::S ∧
      pushOR 3 (tailWR w S)=(.O,k+1)::R :=
  cNoResetClockNeedsBWord h macroReachCanonical macroReachGuarded ho hm k L R hl hr

theorem pinnedCNoResetClockNeedsEarlierAWordOne {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (k : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::L) (hr : s.R=(.O,k+1)::R) :
    ∃ i w S, i+4=n ∧ MacroAt i
      ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::L,(.O,0)::(.Z,0)::(.W,w)::S⟩ ∧
      pushOR 3 (tailWR w S)=(.O,k+1)::R :=
  cNoResetClockNeedsEarlierAWordOne h macroReachCanonical macroReachGuarded ho hm k L R hl hr

#print axioms pinnedCNoResetClockNeedsBWord
#print axioms pinnedCNoResetClockNeedsEarlierAWordOne

theorem pinnedCNoResetClockNeedsThreeOlderInputs {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    ∃ i u a d S, i+a+4=n ∧ MacroAt i u ∧ NoResetOlderInput t b d L S a u ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R :=
  cNoResetClockNeedsThreeOlderInputs h macroReachCanonical macroReachGuarded ho hwide hm k t b L R hl hr

theorem pinnedLargeOddEWordNeedsEarlierBirth {n : Nat} {s : Config} (h : MacroAt n s)
    (hf : HasLargeOddEWord s.L) :
    ∃ i < n, ∃ t, MacroAt i t ∧ LargeOddEWordBirth t :=
  largeOddEWordNeedsEarlierBirth h macroReachCanonical macroReachGuarded hf

#print axioms pinnedCNoResetClockNeedsThreeOlderInputs
#print axioms pinnedLargeOddEWordNeedsEarlierBirth

theorem pinnedLargeOddAnchorNeedsEarlierFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (hf : HasLargeOddEWord s.L) :
    ∃ i u, i+1<n ∧ MacroAt i u ∧ LargeOddAnchorFrontier u :=
  largeOddAnchorNeedsEarlierFrontier h macroReachCanonical macroReachGuarded hf

theorem pinnedANakedWTwoClockNeedsCoupledSupport {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mAR) (t b j : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,0)::(.Z,0)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.W,1)::(.O,j)::R) :
    ∃ i u, i<n ∧ MacroAt i u ∧ ANakedWTwoClockSupport t b j L R u :=
  aNakedWTwoClockNeedsCoupledSupport h macroReachCanonical macroReachGuarded hm t b j L R ht hl hr

#print axioms pinnedLargeOddAnchorNeedsEarlierFrontier
#print axioms pinnedANakedWTwoClockNeedsCoupledSupport

theorem pinnedNoOlderBClockOnShortPrefix {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mBR) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,0)::(.W,0)::(.Z,0)::(.W,d)::R) : False :=
  noOlderBClockOnShortPrefix h macroReachCanonical macroReachGuarded ho hm t b d L R hl hr

theorem pinnedCNoResetClockNeedsNineOlderInput {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    ∃ i u d S, i+9=n ∧ MacroAt i u ∧ NoResetNineOlderInput t b d L S u ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R :=
  cNoResetClockNeedsNineOlderInput h macroReachCanonical macroReachGuarded ho hwide hpair hm k t b L R ht hl hr

theorem pinnedCNoResetClockNeedsEarlierWideClock {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    ∃ i u a d S, i+a=n ∧ MacroAt i u ∧ NoResetEarlierWideClock t b d L S a u ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R :=
  cNoResetClockNeedsEarlierWideClock h macroReachCanonical macroReachGuarded ho hwide hpair hm k t b L R ht hl hr

#print axioms pinnedNoOlderBClockOnShortPrefix
#print axioms pinnedCNoResetClockNeedsNineOlderInput
#print axioms pinnedCNoResetClockNeedsEarlierWideClock

theorem pinnedBZeroWideClockNeedsThirdEarlierC {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mBR) (t b d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.W,b)::L)
    (hr : s.R=(.O,1)::(.Z,0)::(.W,t+1)::(.O,1)::(.Z,0)::(.W,d)::R) :
    ∃ i p g j, i+4=n ∧ MacroAt i p ∧ p.mode=.mCL ∧
      p.L=(.O,1)::(.W,j)::(.O,0)::(.Z,0)::(.O,0)::(.W,b)::L ∧
      CBeforeOlderBareEStrip g 1 ((.Z,0)::(.W,d)::R) p.R ∧ t+1=g+j+1 :=
  bZeroWideClockNeedsThirdEarlierC h macroReachCanonical macroReachGuarded hm t b d L R hl hr

theorem pinnedCNoResetClockNeedsEarlierCBoundary {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    ∃ i u a d S, i+a=n ∧ MacroAt i u ∧ NoResetEarlierCBoundary t b d L S a u ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R :=
  cNoResetClockNeedsEarlierCBoundary h macroReachCanonical macroReachGuarded ho hwide hpair hm k t b L R ht hl hr

#print axioms pinnedBZeroWideClockNeedsThirdEarlierC
#print axioms pinnedCNoResetClockNeedsEarlierCBoundary

theorem pinnedCLongOlderSeedNeedsSweepOrWrite {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mCL) (j q d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,j)::(.O,q)::L) (hr : s.R=(.O,2)::(.Z,0)::(.W,d)::R) :
    ∃ i p a, i+a+1=n ∧ MacroAt i p ∧ LongOlderSeedInput j q d L R a p :=
  cLongOlderSeedNeedsSweepOrWrite h macroReachCanonical macroReachGuarded ho hm j q d L R hl hr

theorem pinnedCShortOlderSeedNeedsSweepOrWrite {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mCL) (j q w d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,1)::(.W,j)::(.O,q)::L)
    (hr : s.R=(.O,0)::(.W,w)::(.O,1)::(.Z,0)::(.W,d)::R) :
    ∃ i p a, i+a=n ∧ MacroAt i p ∧ ShortOlderSeedInput j q w d L R a p :=
  cShortOlderSeedNeedsSweepOrWrite h macroReachCanonical macroReachGuarded hm j q w d L R hl hr

#print axioms pinnedCLongOlderSeedNeedsSweepOrWrite
#print axioms pinnedCShortOlderSeedNeedsSweepOrWrite

theorem pinnedRightWideClockNeedsEarlierB {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) (hW : RightWideClock s.R) :
    ∃ i p, i<n ∧ MacroAt i p ∧ RightClockBPrecursor p :=
  rightWideClockNeedsEarlierB h macroReachCanonical macroReachGuarded ho hW

theorem pinnedCNoResetClockNeedsRightBOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ RightClockBPrecursor p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) :=
  cNoResetClockNeedsRightBOrLargeE h macroReachCanonical macroReachGuarded ho hwide hpair hm k t b L R ht hl hr

theorem pinnedRightClockBNeedsInput {n : Nat} {s : Config} (h : MacroAt n s) (hB : RightClockBPrecursor s) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ RightClockBInput p :=
  rightClockBNeedsInput h hB

#print axioms pinnedRightWideClockNeedsEarlierB
#print axioms pinnedCNoResetClockNeedsRightBOrLargeE
#print axioms pinnedRightClockBNeedsInput

theorem pinnedRightClockBNeedsOneOfTwoAHeads {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) (hB : RightClockBPrecursor s) :
    ∃ i p, i<n ∧ MacroAt i p ∧ p.mode=.mAR ∧
      ∃ w R, p.R=(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R ∨
             p.R=(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R :=
  rightClockBNeedsOneOfTwoAHeads h macroReachCanonical macroReachGuarded ho hB

#print axioms pinnedRightClockBNeedsOneOfTwoAHeads

theorem pinnedEOneWordZeroNeedsReset {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mEL) (w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=L) (hr : s.R=(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i, i+1=n ∧ MacroAt i ⟨.mEL,(.O,0)::(.W,0)::L,(.W,w)::R⟩ :=
  eOneWordZeroNeedsReset h macroReachCanonical macroReachGuarded hm w L R hl hr

#print axioms pinnedEOneWordZeroNeedsReset

theorem pinnedAOneZeroKeyNeedsFOrEReset {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mAR) (w : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    (∃ i L, i+2=n ∧
       (MacroAt i ⟨.mFL,(.O,0)::L,(.Z,0)::(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩ ∨
        MacroAt i ⟨.mFL,(.O,2)::L,(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩)) ∨
    (∃ i z L, i+2=n ∧ MacroAt i
      ⟨.mEL,(.O,0)::(.W,0)::(.O,0)::(.Z,z+1)::L,(.W,w)::R⟩) ∨
    (∃ i L, i+3=n ∧ MacroAt i
      ⟨.mEL,(.O,0)::(.W,0)::(.O,0)::L,(.W,w)::R⟩ ∧
        (L=[] ∨ ∃ T, L=(.Z,0)::T)) :=
  aOneZeroKeyNeedsFOrEReset h macroReachCanonical macroReachGuarded ho hm w R hr

#print axioms pinnedAOneZeroKeyNeedsFOrEReset

theorem pinnedAOneZeroKeyNeedsFBeforeCWordFrontier {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mAR) (w : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i L, i+2=n ∧
       (MacroAt i ⟨.mFL,(.O,0)::L,(.Z,0)::(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩ ∨
        MacroAt i ⟨.mFL,(.O,2)::L,(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩) :=
  aOneZeroKeyNeedsFBeforeCWordFrontier h macroReachCanonical macroReachGuarded ho hpair hwide hC hm w R hr

#print axioms pinnedAOneZeroKeyNeedsFBeforeCWordFrontier

theorem pinnedAZeroKeyNeedsWordSweep {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mAR) (w : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ AZeroKeyInput w R p :=
  aZeroKeyNeedsWordSweep h macroReachCanonical macroReachGuarded hm w R hr

#print axioms pinnedAZeroKeyNeedsWordSweep

theorem pinnedEmptyBKeyNeedsBareE {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mBR) (hl : s.L=[]) (c v w : Nat) (R : List (TokR × Nat))
    (hr : s.R=(.O,c)::(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    ∃ i, i+2=n ∧ MacroAt i
      ⟨.mEL,[(.Z,0),(.O,0)],(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩ :=
  emptyBKeyNeedsBareE h macroReachCanonical macroReachGuarded hm hl c v w R hr

#print axioms pinnedEmptyBKeyNeedsBareE

theorem pinnedBareEKeyNeedsResetOrC {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mEL) (v w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=L) (hr : s.R=(.W,v)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R) :
    (∃ i, i+1=n ∧ MacroAt i ⟨.mEL,(.O,0)::(.W,v)::L,(.W,0)::(.Z,0)::(.W,w)::R⟩) ∨
    (∃ i d, i+1=n ∧ v=d+1 ∧ MacroAt i
      ⟨.mCL,(.O,1)::L,(.O,0)::(.W,d)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩) ∨
    (∃ i k d, i+2=n ∧ v=d+k+2 ∧ MacroAt i
      ⟨.mCL,(.O,1)::(.W,k)::L,(.O,0)::(.W,d)::(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::R⟩) :=
  bareEKeyNeedsResetOrC h macroReachCanonical macroReachGuarded hm v w L R hl hr

#print axioms pinnedBareEKeyNeedsResetOrC

theorem pinnedRightKeyScopeBeforeLongWriter {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hA : MacroPrefixAvoids n ALongKeyWriter) :
    RightKeyScope s :=
  rightKeyScopeBeforeLongWriter h macroReachCanonical macroReachGuarded ho hpair hwide hC hA

#print axioms pinnedRightKeyScopeBeforeLongWriter

theorem pinnedALongKeyWriterNeedsEReset {n : Nat} {s : Config} (h : MacroAt n s)
    (hA : ALongKeyWriter s) :
    ∃ i u, i+3=n ∧ MacroAt i u ∧ ELongKeyLeftSource u :=
  aLongKeyWriterNeedsEReset h macroReachCanonical macroReachGuarded hA

#print axioms pinnedALongKeyWriterNeedsEReset

theorem pinnedCNoResetClockNeedsLeftResetOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ ELongKeyLeftSource p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) :=
  cNoResetClockNeedsLeftResetOrLargeE h macroReachCanonical macroReachGuarded ho hpair hwide hC hm k t b L R ht hl hr

#print axioms pinnedCNoResetClockNeedsLeftResetOrLargeE

theorem pinnedOddLeftKeyScopeBeforeUnpairedWriter {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter) : OddLeftKeyScope s :=
  oddLeftKeyScopeBeforeUnpairedWriter h macroReachCanonical macroReachGuarded ho hw

#print axioms pinnedOddLeftKeyScopeBeforeUnpairedWriter

theorem pinnedUnpairedOddWriterHasThreeShapes {n : Nat} {s : Config} (h : MacroAt n s)
    (hw : FUnpairedOddKeyWriter s) : FUnpairedOddLeftShape s.L :=
  unpairedOddWriterHasThreeShapes h macroReachCanonical hw

#print axioms pinnedUnpairedOddWriterHasThreeShapes

theorem pinnedCNoResetClockNeedsUnpairedFOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ FUnpairedOddKeyWriter p ∧ FUnpairedOddLeftShape p.L) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) :=
  cNoResetClockNeedsUnpairedFOrLargeE h macroReachCanonical macroReachGuarded ho hpair hwide hC hm k t b L R ht hl hr

#print axioms pinnedCNoResetClockNeedsUnpairedFOrLargeE

theorem pinnedUnpairedOddWriterNeedsAOne {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hw : FUnpairedOddKeyWriter s) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ AOneBeforeOddKeyWriter p :=
  unpairedOddWriterNeedsAOne h macroReachCanonical macroReachGuarded ho hw

#print axioms pinnedUnpairedOddWriterNeedsAOne

theorem pinnedAOneZeroRawKeyNeedsEarlierE {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mAR) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::(.Z,0)::L) (hb : LeftKeyBase L) (hr : s.R=(.O,0)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ ELongZeroBeforeRawKey p :=
  aOneZeroRawKeyNeedsEarlierE h macroReachCanonical macroReachGuarded ho hm L R hl hb hr

#print axioms pinnedAOneZeroRawKeyNeedsEarlierE

theorem pinnedRightWordOneScopeBeforeShort {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) : RightWordOneScope s :=
  rightWordOneScopeBeforeShort h macroReachCanonical macroReachGuarded ho

#print axioms pinnedRightWordOneScopeBeforeShort

theorem pinnedAOneOneNeedsPairedBOrLongE {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hm : s.mode=.mAR) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,0)::T) (hne : T≠[]) (hr : s.R=(.O,0)::R) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ AOneOneInput T p :=
  aOneOneNeedsPairedBOrLongE h macroReachCanonical macroReachGuarded ho hm T R hl hne hr

#print axioms pinnedAOneOneNeedsPairedBOrLongE

theorem pinnedCNoResetClockNeedsEvenBOrE {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ (BPairedEvenRawKey p ∨ (p.mode=.mEL ∧ ELongASelectorLeft p.L))) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) :=
  cNoResetClockNeedsEvenBOrE h macroReachCanonical macroReachGuarded ho hpair hwide hC hm k t b L R ht hl hr

#print axioms pinnedCNoResetClockNeedsEvenBOrE

theorem pinnedBPairedEvenNeedsEarlierOddWordB {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hb : BPairedEvenRawKey s) :
    ∃ i p, i+2=n ∧ MacroAt i p ∧ BOddWordRawKey p :=
  bPairedEvenNeedsEarlierOddWordB h macroReachCanonical macroReachGuarded ho hw hb

#print axioms pinnedBPairedEvenNeedsEarlierOddWordB

theorem pinnedBOddWordNeedsEarlierALongSelector {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (hB : BOddWordRawKey s) :
    ∃ i p, i<n ∧ MacroAt i p ∧ AThreeBeforeOddKeyWriter p :=
  bOddWordNeedsEarlierALongSelector h macroReachCanonical macroReachGuarded ho hw hB

#print axioms pinnedBOddWordNeedsEarlierALongSelector

theorem pinnedAThreeOddSelectorNeedsWTwoLong {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) (ha : AThreeBeforeOddKeyWriter s) :
    ∃ i p, i+1=n ∧ MacroAt i p ∧ AWTwoBeforeLongSelector p :=
  aThreeOddSelectorNeedsWTwoLong h macroReachCanonical macroReachGuarded ho ha

#print axioms pinnedAThreeOddSelectorNeedsWTwoLong

theorem pinnedCNoResetClockNeedsLongSweepOrE {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ (AWTwoBeforeLongSelector p ∨ CSweepTo ELongASelectorLeft p)) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) :=
  cNoResetClockNeedsLongSweepOrE h macroReachCanonical macroReachGuarded ho hpair hwide hC hm k t b L R ht hl hr

#print axioms pinnedCNoResetClockNeedsLongSweepOrE

theorem pinnedBWOneOTwoAbsentBeforeShort {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) : ¬BRightWOneOTwo s :=
  bWOneOTwoAbsentBeforeShort h macroReachCanonical macroReachGuarded ho

#print axioms pinnedBWOneOTwoAbsentBeforeShort

theorem pinnedRightThreeScopeBeforeShort {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) : RightThreeScope s :=
  rightThreeScopeBeforeShort h macroReachCanonical macroReachGuarded ho

#print axioms pinnedRightThreeScopeBeforeShort

theorem pinnedCNoResetClockNeedsSweepsOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ CSweepTo ELongASelectorLeft p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) :=
  cNoResetClockNeedsSweepsOrLargeE h macroReachCanonical macroReachGuarded ho hpair hwide hC hm k t b L R ht hl hr

#print axioms pinnedCNoResetClockNeedsSweepsOrLargeE

theorem pinnedCNoResetClockNeedsEarlierRawSweepOrLargeE {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ CSweepTo SelectorEarlierELeft p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R) :=
  cNoResetClockNeedsEarlierRawSweepOrLargeE h macroReachCanonical macroReachGuarded ho hpair hwide hC hm k t b L R ht hl hr

#print axioms pinnedCNoResetClockNeedsEarlierRawSweepOrLargeE

theorem pinnedCNoResetClockNeedsDonorFrontiers {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ CSweepTo DonorELeft p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R ∧
      ∃ j p, j<i ∧ MacroAt j p ∧ (BigOddASweepSource p ∨ CSweepTo BigOddDonorLeft p)) :=
  cNoResetClockNeedsDonorFrontiers h macroReachCanonical macroReachGuarded ho hpair hwide hC hm k t b L R ht hl hr

#print axioms pinnedCNoResetClockNeedsDonorFrontiers

theorem pinnedCNoResetClockNeedsRefinedDonorFrontiers {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hm : s.mode=.mCL) (k t b : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat)) (ht : t%2=0)
    (hl : s.L=(.O,1)::(.W,0)::(.O,1)::(.W,t)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.O,k+1)::R) :
    (∃ i p, i<n ∧ MacroAt i p ∧ CSweepTo DonorELeft p) ∨
    (∃ i d S, i+9=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,t+2)::(.Z,1)::(.W,b)::L,(.W,d)::S⟩ ∧
      pushOR 3 (tailWR d S)=(.O,k+1)::R ∧
      ∃ j p, j<i ∧ MacroAt j p ∧ (BigOddASweepEarlierFrame p ∨ CSweepTo BigOddDonorLeft p)) :=
  cNoResetClockNeedsRefinedDonorFrontiers h macroReachCanonical macroReachGuarded ho hpair hwide hC hm k t b L R ht hl hr

#print axioms pinnedCNoResetClockNeedsRefinedDonorFrontiers

theorem pinnedEvenLongClockConsumesX {n : Nat} (a b k : Nat) (Q : List (TokL × Nat))
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,k)::Q,[(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,2*b+3)]⟩) :
    MacroAt (n+132) ⟨.mAR,(.O,0)::(.W,k+1)::Q,
      [(.O,0),(.Z,0),(.W,2*a+2),(.O,1),(.W,2*b+11)]⟩ ∧ ClockQuiet ((.W,k)::Q) n 132 :=
  evenLongClockConsumesX a b k Q h

#print axioms pinnedEvenLongClockConsumesX

theorem pinnedCArbitraryPacketThroughRecovery {n : Nat} (v a b k : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (hb : ClockBudget 40 (b::R))
    (h : MacroAt n ⟨.mCL,(.W,2*v+4)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,
      (.O,0)::(.W,2*a+12)::(.O,1)::(.W,b)::corePack R⟩) :
    ∃ d S, clockSweep 40 (b::R)=d::S ∧
      MacroAt (n+packetRecoveryCount R.length)
        ⟨.mAR,(.O,0)::(.W,k+1)::T,
          (.O,0)::(.Z,0)::(.W,2*v+2)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,d)::corePack S⟩ ∧
      ClockQuiet ((.W,k)::T) (n+packetDonorCount R.length) (fullClockCount (R.length+1)) :=
  cArbitraryPacketThroughRecovery v a b k R T hb h

#print axioms pinnedCArbitraryPacketThroughRecovery

theorem pinnedArbitraryEvenClockConsumesX {n : Nat} (a b k : Nat)
    (R : List Nat) (T : List (TokL × Nat))
    (hR : ClockBudget 8 (b::R))
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,k)::T,
      (.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,b)::corePack R⟩) :
    ∃ d S, clockSweep 8 (b::R)=d::S ∧
      MacroAt (n+fullClockCount R.length) ⟨.mAR,(.O,0)::(.W,k+1)::T,
        (.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,d)::corePack S⟩ ∧
      ClockQuiet ((.W,k)::T) n (fullClockCount R.length) :=
  arbitraryEvenClockConsumesX a b k R T hR h

#print axioms pinnedArbitraryEvenClockConsumesX

theorem pinnedFourEvenClockConsumesX {n : Nat} (a b c d k : Nat) (Q : List (TokL × Nat))
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,k)::Q,[(.W,1),(.O,1),(.W,2*a+3),(.O,1),(.W,2*b+17),(.O,1),(.W,2*c+33),(.O,1),(.W,2*d+3)]⟩) :
    MacroAt (n+2292) ⟨.mAR,(.O,0)::(.W,k+1)::Q,
      [(.O,0),(.Z,0),(.W,2*a+2),(.O,1),(.W,2*b+9),(.O,1),(.W,2*c+1),(.O,1),(.W,2*d+131)]⟩ ∧
      ClockQuiet ((.W,k)::Q) n 2292 :=
  fourEvenClockConsumesX a b c d k Q h

#print axioms pinnedFourEvenClockConsumesX

theorem pinnedETallClockNeedsSevenEarlierB {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L)) (hm : s.mode=.mEL)
    (j w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,j+2)::L) (hr : s.R=(.W,1)::(.O,1)::(.W,w)::R) :
    ∃ i, i+7=n ∧ MacroAt i ⟨.mBR,(.O,j+3)::L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,w+1)::R⟩ :=
  eTallClockNeedsSevenEarlierB h macroReachCanonical macroReachGuarded ho hwide hm j w L R hl hr

#print axioms pinnedETallClockNeedsSevenEarlierB

theorem pinnedETallClockExcessNeedsEarlierBuriedE {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L)) (hm : s.mode=.mEL)
    (j w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,j+5)::L) (hr : s.R=(.W,1)::(.O,1)::(.W,w)::R) :
    ∃ i, i+11=n ∧ MacroAt i ⟨.mEL,(.Z,0)::(.W,1)::(.O,j+3)::L,(.W,w+1)::R⟩ :=
  eTallClockExcessNeedsEarlierBuriedE h macroReachCanonical macroReachGuarded ho hwide hm j w L R hl hr

#print axioms pinnedETallClockExcessNeedsEarlierBuriedE

theorem pinnedELevelThreeClockNeedsDeepBareEOrAlternative {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n)
    (hpair : MacroPrefixAvoids n (fun u => HasPairObstruction u.L))
    (hwide : MacroPrefixAvoids n (fun u => HasWideZeroWord u.L))
    (hC : MacroPrefixAvoids n CWordSupportFrontier)
    (hF : MacroPrefixAvoids n FUnpairedOddKeyWriter) (hm : s.mode=.mEL)
    (k b w d : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hl : s.L=(.O,2)::(.W,k)::(.Z,1)::(.W,b)::L)
    (hr : s.R=(.W,1)::(.O,1)::(.W,w+1)::(.O,1)::(.W,d)::R) :
    (∃ i j p, i+13=n ∧ w+1=p+1+j ∧
       MacroAt i ⟨.mCL,(.O,1)::(.W,j)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::(.Z,1)::(.W,b)::L,
         (.O,0)::(.W,p)::(.O,1)::(.W,d)::R⟩) ∨
    (∃ i, i+15=n ∧
      MacroAt i ⟨.mAR,(.O,0)::(.W,w+1)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::(.Z,1)::(.W,b)::L,
         (.Z,0)::(.W,d+1)::R⟩) ∨
    (∃ i, i+22=n ∧
      MacroAt i ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,w)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::(.Z,1)::(.W,b)::L,
         (.W,d+1)::R⟩) :=
  eLevelThreeClockNeedsDeepBareEOrAlternative h macroReachCanonical macroReachGuarded ho hpair hwide hC hF hm k b w d L R hl hr

#print axioms pinnedELevelThreeClockNeedsDeepBareEOrAlternative

theorem pinnedDeepBareLeftPacketEarlierWriter {n : Nat} {s : Config} (h : MacroAt n s)
    (ho : NoAShortObstructionBefore n) (hw : MacroPrefixAvoids n FUnpairedOddKeyWriter)
    (v k b : Nat) (L : List (TokL × Nat))
    (hf : HasZeroPrefixPayload
      (· = (.W,0)::(.Z,0)::(.W,v)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::(.Z,1)::(.W,b)::L) s.L) :
    (∃ i R, i<n ∧ MacroAt i
      ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.W,v)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::(.Z,1)::(.W,b)::L,R⟩) ∨
    (∃ i R, i+1<n ∧ ¬StartsO R ∧ MacroAt i
      ⟨.mAR,(.O,0)::(.Z,0)::(.W,v)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::(.Z,1)::(.W,b)::L,(.W,0)::R⟩) :=
  deepBareLeftPacketEarlierWriter h macroReachCanonical macroReachGuarded ho hw v k b L hf

#print axioms pinnedDeepBareLeftPacketEarlierWriter

theorem pinnedENonresetOHeadCStripCopyExact {n : Nat} {s : Config} (h : MacroAt n s)
    (hm : s.mode=.mEL) (c w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (hz : ¬ZeroRight R) (hl : s.L=(.O,c)::L) (hr : s.R=(.W,w)::R) :
    ∃ i p g j, i+2=n ∧ MacroAt i p ∧ p.mode=.mCL ∧
      p.L=(.O,1)::(.W,j)::(.O,c)::L ∧
      pushZ1R (pushOR 1 p.R)=(.W,g)::R ∧ w=g+j+1 ∧
      (p.R=[(.O,0)] → w=j+1 ∧ R=[]) ∧
      (∀ S, p.R=(.O,2)::S → w=j+1 ∧ R=(.O,1)::S) :=
  eNonresetOHeadCStripCopyExact h macroReachCanonical macroReachGuarded hm c w L R hz hl hr

#print axioms pinnedENonresetOHeadCStripCopyExact

#print axioms pinnedReachableCLeft
#print axioms pinnedNoBadBZeroWrite
#print axioms literalHaltIffReachableCSweep

#print axioms entry701
#print axioms guarded_list_counter_step_sound
#print axioms step_halt
#print axioms literalHaltIffReachableFive

end BusyBeaver.M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA.PriorGuarded
