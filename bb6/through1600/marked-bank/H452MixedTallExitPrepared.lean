import H452DigitHeadExit
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def mixedExitTailBase : List Nat := mixedEndingBase.tail

theorem h452MixedTallExitBase {n : Nat} (L : DigitLeftFrame)
    (H : MacroAt n ⟨.mBR,L.tape,oddRelayFeed mixedPreparedBase⟩) :
    let E := digitLeftRunLinear mixedScheduleBase mixedPreparedBase 0 L
    MacroAt (n+mixedElapsedBase+4589)
      ⟨.mBR,(.O,1)::(.W,2*E.a+6)::(.O,1)::(.W,E.z+4)::E.tail,
        (.W,8)::corePack (clockSweep 16 mixedExitTailBase)⟩ := by
  dsimp only
  have E := h452MixedExactBase516 L H
  have Q : mixedEndingBase = 11::mixedExitTailBase := rfl
  have F := h452MixedEndingBaseCanExit
  rw [Q] at E F
  have N : mixedExitTailBase ≠ [] := by intro V; contradiction
  have T := h452DigitHeadExit _ _ N F E
  have C : coreCount mixedExitTailBase.length=4589 := by decide +kernel
  rw [C] at T
  exact T
#print axioms h452MixedTallExitBase

def mixedExitTailPlusFour : List Nat := mixedEndingPlusFour.tail

theorem h452MixedTallExitPlusFour {n : Nat} (L : DigitLeftFrame)
    (H : MacroAt n ⟨.mBR,L.tape,oddRelayFeed mixedPreparedPlusFour⟩) :
    let E := digitLeftRunLinear mixedSchedulePlusFour mixedPreparedPlusFour 0 L
    MacroAt (n+mixedElapsedPlusFour+4589)
      ⟨.mBR,(.O,1)::(.W,2*E.a+6)::(.O,1)::(.W,E.z+4)::E.tail,
        (.W,8)::corePack (clockSweep 16 mixedExitTailPlusFour)⟩ := by
  dsimp only
  have E := h452MixedExactPlusFour516 L H
  have Q : mixedEndingPlusFour = 11::mixedExitTailPlusFour := rfl
  have F := h452MixedEndingPlusFourCanExit
  rw [Q] at E F
  have N : mixedExitTailPlusFour ≠ [] := by intro V; contradiction
  have T := h452DigitHeadExit _ _ N F E
  have C : coreCount mixedExitTailPlusFour.length=4589 := by decide +kernel
  rw [C] at T
  exact T
#print axioms h452MixedTallExitPlusFour
end BB6.H452
