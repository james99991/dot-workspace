import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000
theorem h452LateTripleAlignmentLiteral {n : Nat} (a p q : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat)) (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+2)::(.O,1)::(.W,0)::L,(.W,2*p+2)::(.O,1)::(.W,2*q+1)::R⟩) :
    MacroAt (n+14) ⟨.mBR,(.O,2)::(.W,2*p+1)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*q+1)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+2)::(.O,1)::(.W,0)::L,(.O,2)::(.W,2*p+1)::(.O,1)::(.W,2*q+1)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+2)::(.O,1)::(.W,0)::L,(.W,0)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,2*q+1)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,0)::L,(.W,2*a+3)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,2*q+1)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::L,(.W,2*a+3)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,2*q+1)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*a+3)::(.Z,0)::(.W,0)::L,(.O,1)::(.W,2*p+1)::(.O,1)::(.W,2*q+1)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*a+3)::(.Z,0)::(.W,0)::L,(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::(.W,2*q+1)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,0)::(.W,0)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::(.W,2*q+1)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::L,(.O,0)::(.W,2*p+1)::(.O,1)::(.W,2*q+1)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::L,(.Z,0)::(.W,2*p+1)::(.O,1)::(.W,2*q+1)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*a+2)::(.Z,0)::(.W,0)::L,(.O,0)::(.Z,0)::(.W,2*p+1)::(.O,1)::(.W,2*q+1)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::L,(.W,2*p+1)::(.O,1)::(.W,2*q+1)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mAR,(.O,0)::(.W,2*p+2)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::L,(.O,1)::(.W,2*q+1)::R⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mFL,(.O,0)::(.W,2*p+2)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::L,(.Z,0)::(.O,0)::(.W,2*q+1)::R⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mBR,(.O,2)::(.W,2*p+1)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*q+1)::R⟩ := .next H13 (by core_step)
  exact H14
#print axioms h452LateTripleAlignmentLiteral
end BB6.H452
