import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000
theorem h452PostW10TransferLiteralBeforeTall {n : Nat} (a b e p : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*e+1)::L,(.W,2*p+2)::R⟩) :
    MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*e)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*e+1)::L,(.O,2)::(.W,2*p+1)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+4)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*e+1)::L,(.W,0)::(.O,1)::(.W,2*p+1)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*e+1)::L,(.W,2*a+5)::(.O,1)::(.W,2*p+1)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*e+1)::L,(.W,2*b+2)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*e+1)::L,(.O,0)::(.W,2*b+2)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*e+1)::L,(.Z,0)::(.W,2*b+2)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*e)::L,(.O,0)::(.Z,0)::(.W,2*b+2)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*e)::L,(.W,2*b+2)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mBR,(.W,2*b+3)::(.O,0)::(.W,2*e)::L,(.O,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+1)::R⟩ := .next H8 (by simp [stepMacro, pushWL, pushOL, pushZ1L, pushOR, Nat.mul_succ] <;> omega)
  have H10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*e)::L,(.W,2*a+5)::(.O,1)::(.W,2*p+1)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*e)::L,(.O,1)::(.W,2*p+1)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*e)::L,(.Z,0)::(.O,0)::(.W,2*p+1)::R⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*e)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::R⟩ := .next H12 (by core_step)
  exact H13
#print axioms h452PostW10TransferLiteralBeforeTall
theorem h452PostW10TransferLiteralBeforeShort {n : Nat} (a b e p : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*e)::L,(.W,2*p+6)::R⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*p+5)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*e)::L,(.O,2)::(.W,2*p+5)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+3)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*e)::L,(.W,0)::(.O,1)::(.W,2*p+5)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*e)::L,(.W,2*a+4)::(.O,1)::(.W,2*p+5)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,2*b+3)::(.O,0)::(.W,2*e)::L,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+5)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*b+2)::(.O,0)::(.W,2*e)::L,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+5)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*b+2)::(.O,0)::(.W,2*e)::L,(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+5)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+5)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+5)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*p+5)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.O,0)::(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*p+5)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.W,2*a+4)::(.O,1)::(.W,2*p+5)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*p+5)::R⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+5)::R⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+5)::R⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+5)::R⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+5)::R⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*p+5)::R⟩ := .next H16 (by core_step)
  have H18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*e)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*p+5)::R⟩ := .next H17 (by core_step)
  exact H18
#print axioms h452PostW10TransferLiteralBeforeShort
end BB6.H452
