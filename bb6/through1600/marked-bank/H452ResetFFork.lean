import H452DonorResetInduction

namespace BB6.H452
set_option maxHeartbeats 1500000

/-- At the measured F-frame the narrow W1 case consumes the word
and merges the O tokens. This is a genuine literal step. -/
theorem h452ResetFConsumesW1 {n : Nat} (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::L,R⟩) :
    MacroAt (n+1) ⟨.mBR,(.O,4)::L,pushOR 1 (push01PairsR 1 R)⟩ :=
  .next H rfl

/-- If the left word is wide, the identical mode and neighbouring
tags do not merge. The width is shortened and is left in the frame. -/
theorem h452ResetFLeavesWideWord {n : Nat} (w : Nat) (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n ⟨.mFL,(.O,2)::(.W,w+1)::(.O,1)::L,R⟩) :
    MacroAt (n+1) ⟨.mBR,(.O,2)::(.W,w)::(.O,1)::L,pushOR 1 (push01PairsR 1 R)⟩ :=
  .next H rfl

#print axioms h452ResetFConsumesW1
#print axioms h452ResetFLeavesWideWord
end BB6.H452
