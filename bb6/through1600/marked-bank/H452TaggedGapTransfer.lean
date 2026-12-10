import H452SymbolicContextLink
import H452AllFrames

namespace BB6.H452.Symbolic

/-- Turn a checked finite tagged replay into a transition on an actual
tape whose old tags are already fixed and whose right bank pays its fee. -/
theorem h452TaggedGapTransfer
    (env : Nat → Nat) (s t : SymConfig) (off fee k n : Nat)
    (L : List (TokL × Nat)) (R : List Nat) (fs : List Bool)
    (P : AllTagsBelow off s.L) (Q : AllTagsBelow off s.R)
    (B : ClockBudget fee R) (F : fee%2=0)
    (Run : contextualReplay fs
      ⟨s.mode,s.L,s.R++packRails (minBudgetRails fee R.length off)⟩=some (k,t))
    (At : MacroAt n ⟨s.mode,evalL env s.L++L,evalR env s.R++corePack R⟩) :
    ∃ env', MacroAt (n+k) (interp env' (addLeftContext (literalsOnlyL L) t)) := by
  obtain ⟨env',E⟩ := h452LinkTaggedGapInput env s off fee L R P Q B F
  exact ⟨env',contextualReplay_sound tickKeepsContext env' (literalsOnlyL L) fs Run (E.symm ▸ At)⟩

#print axioms h452TaggedGapTransfer
end BB6.H452.Symbolic
