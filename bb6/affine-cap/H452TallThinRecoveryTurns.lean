import H452TallMixedFullPath
namespace BB6.H452
/-- Exact branch after the second recovered core, with stored thin width 1. -/
theorem h452TallPostSecondThin1 {n : Nat} (a b d : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.W,d+1)::R⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := by
  have P1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,2)::(.W,d)::R⟩ := .next H (by core_step)
  have P2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.W,0)::(.O,1)::(.W,d)::R⟩ := .next P1 (by core_step)
  have P3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P2 (by core_step)
  have P4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P3 (by core_step)
  have P5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,a)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P4 (by core_step)
  have P6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,a)::T,(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P5 (by core_step)
  have P7 : MacroAt (n+7) ⟨.mBR,(.O,4)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P6 (by core_step)
  have P8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P7 (by core_step)
  have P9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,a)::T,(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P8 (by core_step)
  have P10 : MacroAt (n+10) ⟨.mBR,(.O,5)::(.W,a)::T,(.O,0)::(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P9 (by core_step)
  have P11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,a)::T,(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P10 (by core_step)
  have P12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,a)::T,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P11 (by core_step)
  have P13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,3)::(.W,a)::T,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P12 (by core_step)
  have P14 : MacroAt (n+14) ⟨.mEL,(.O,3)::(.W,a)::T,(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P13 (by core_step)
  have P15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,a+1)::T,(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P14 (by core_step)
  have P16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,a+3)::T,(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P15 (by core_step)
  have P17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,a+3)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P16 (by core_step)
  have P18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P17 (by core_step)
  exact P18
#print axioms h452TallPostSecondThin1
/-- Exact branch after the second recovered core, with stored thin width 3. -/
theorem h452TallPostSecondThin3 {n : Nat} (a b d : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,3)::(.O,1)::(.W,a)::T,(.W,d+1)::R⟩) :
    MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,d)::R⟩ := by
  have P1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,3)::(.O,1)::(.W,a)::T,(.O,2)::(.W,d)::R⟩ := .next H (by core_step)
  have P2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+1)::(.Z,0)::(.W,3)::(.O,1)::(.W,a)::T,(.W,0)::(.O,1)::(.W,d)::R⟩ := .next P1 (by core_step)
  have P3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,3)::(.O,1)::(.W,a)::T,(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P2 (by core_step)
  have P4 : MacroAt (n+4) ⟨.mCL,(.W,3)::(.O,1)::(.W,a)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P3 (by core_step)
  have P5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2)::(.O,1)::(.W,a)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P4 (by core_step)
  have P6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2)::(.O,1)::(.W,a)::T,(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P5 (by core_step)
  have P7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P6 (by core_step)
  have P8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P7 (by core_step)
  have P9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,a)::T,(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P8 (by core_step)
  have P10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P9 (by core_step)
  have P11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P10 (by core_step)
  have P12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P11 (by core_step)
  have P13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P12 (by core_step)
  have P14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P13 (by core_step)
  have P15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P14 (by core_step)
  have P16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P15 (by core_step)
  have P17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P16 (by core_step)
  have P18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P17 (by core_step)
  have P19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P18 (by core_step)
  have P20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P19 (by core_step)
  have P21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P20 (by core_step)
  have P22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P21 (by core_step)
  have P23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,1)::(.W,d)::R⟩ := .next P22 (by core_step)
  have P24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.Z,0)::(.O,0)::(.W,d)::R⟩ := .next P23 (by core_step)
  have P25 : MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,d)::R⟩ := .next P24 (by core_step)
  exact P25
#print axioms h452TallPostSecondThin3
end BB6.H452
