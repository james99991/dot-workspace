import H452TallMixedWeighted

namespace BB6.H452

private def mixedTie : TallCutEntry := ⟨0,9,129,[7,17,1],[]⟩
private def mixedDeep : TallCutEntry := ⟨0,9,129,[7,9,1],[]⟩
private def tieEnd := (h452TallRunMixed [1] mixedTie).getD mixedTie
private def deepEnd := (h452TallRunMixed [0,2] mixedDeep).getD mixedDeep

/-- Two rails tie at the same weighted score 4. The shallower head is
reached first, at stored width 3 (literal W4). -/
theorem h452TallMixedTieFixture :
    h452RailScores (mixedTie.head::mixedTie.rails)=[512,4,4] ∧
    h452TallRunMixed [1] mixedTie=some tieEnd ∧ tieEnd.head=3 ∧
    tieEnd.nextAnyDigit 0=none ∧ mixedTie.nextAnyDigit 2=none := by
  decide +kernel

/-- Lowering the deeper rail overtakes the old limiting rail, changing
the actual checked child sequence to 02 and leaving literal W2. -/
theorem h452TallMixedDeepFixture :
    h452RailScores (mixedDeep.head::mixedDeep.rails)=[512,4,2] ∧
    h452TallRunMixed [0,2] mixedDeep=some deepEnd ∧ deepEnd.head=1 ∧
    deepEnd.nextAnyDigit 0=none ∧ mixedDeep.nextAnyDigit 1=none := by
  decide +kernel

theorem h452TallMixedTieMachine
    (H : MacroAt mixedTie.time mixedTie.config) : MacroAt tieEnd.time tieEnd.config :=
  h452TallRunMixed_sound _ _ _ h452TallMixedTieFixture.2.1 H

theorem h452TallMixedDeepMachine
    (H : MacroAt mixedDeep.time mixedDeep.config) : MacroAt deepEnd.time deepEnd.config :=
  h452TallRunMixed_sound _ _ _ h452TallMixedDeepFixture.2.1 H

/-- The literal exit from an unpaid W2 or W4 is still runnable. Written
for any odd stored head, this is seven machine steps, not a budget jump. -/
theorem h452TallOddRailSeven {n : Nat} (a b c : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n
      ⟨.mBR,(.O,2)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,c)::R⟩ := by
  have h1 : MacroAt (n+1)
      ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,a)::T,(.O,0)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ :=
    .next h (by core_step)
  have h2 : MacroAt (n+2)
      ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,a)::T,(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ :=
    .next h1 (by core_step)
  have h3 : MacroAt (n+3)
      ⟨.mBR,(.O,3)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ :=
    .next h2 (by core_step)
  have h4 : MacroAt (n+4)
      ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,a)::T,(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ :=
    .next h3 (by core_step)
  have h5 : MacroAt (n+5)
      ⟨.mAR,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,a)::T,(.O,1)::(.W,c)::R⟩ :=
    .next h4 (by core_step)
  have h6 : MacroAt (n+6)
      ⟨.mFL,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,a)::T,(.Z,0)::(.O,0)::(.W,c)::R⟩ :=
    .next h5 (by core_step)
  exact .next h6 (by core_step)

theorem h452TallMixedTieExit
    (H : MacroAt tieEnd.time tieEnd.config) :
    MacroAt (tieEnd.time+7)
      ⟨.mBR,(.O,2)::(.W,3)::(.O,1)::(.W,tieEnd.a+2)::tieEnd.suffix,
        (.O,0)::(.Z,0)::(.O,0)::(.W,1)::[(.O,1),(.W,65)]⟩ :=
  h452TallOddRailSeven (tieEnd.a+2) 1 1 tieEnd.suffix [(.O,1),(.W,65)] H

theorem h452TallMixedDeepExit
    (H : MacroAt deepEnd.time deepEnd.config) :
    MacroAt (deepEnd.time+7)
      ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,deepEnd.a+2)::deepEnd.suffix,
        (.O,0)::(.Z,0)::(.O,0)::(.W,33)::[]⟩ :=
  h452TallOddRailSeven (deepEnd.a+2) 0 33 deepEnd.suffix [] H

#print axioms h452TallOddRailSeven
#print axioms h452TallMixedTieExit
#print axioms h452TallMixedDeepExit
#print axioms h452TallMixedTieFixture
#print axioms h452TallMixedDeepFixture
#print axioms h452TallMixedTieMachine
#print axioms h452TallMixedDeepMachine
end BB6.H452
