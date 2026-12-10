import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000
/-- The W10 exit after its two paid tall cores: a 39-literal handoff,
with both deep tapes opaque. Widths here are stored, not physical. -/
theorem h452W10LiteralExit {n : Nat} (a b c : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,2*b+3)::L,(.W,2)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩) :
    MacroAt (n+39) ⟨.mBR,(.O,2)::(.W,2*c+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,0)::(.Z,0)::(.O,0)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,2*b+3)::L,(.O,2)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+1)::(.Z,0)::(.W,2*b+3)::L,(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*b+3)::L,(.W,2*a+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,2*b+3)::L,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*b+2)::L,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*b+2)::L,(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+1)::L,(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+1)::L,(.Z,1)::(.W,2*a+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*b+1)::L,(.O,0)::(.Z,1)::(.W,2*a+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::L,(.W,2*a+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::L,(.O,2)::(.W,2*a+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*b+1)::L,(.W,0)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*b+1)::L,(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+1)::L,(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+1)::L,(.O,1)::(.W,2*a+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+1)::L,(.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H16 (by core_step)
  have H18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H17 (by core_step)
  have H19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,0)::(.W,2*a+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H18 (by core_step)
  have H20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H19 (by core_step)
  have H21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H20 (by core_step)
  have H22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.W,2*a+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H21 (by core_step)
  have H23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,1)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H22 (by core_step)
  have H24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H23 (by core_step)
  have H25 : MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H24 (by core_step)
  have H26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,0)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H25 (by core_step)
  have H27 : MacroAt (n+27) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.Z,0)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H26 (by core_step)
  have H28 : MacroAt (n+28) ⟨.mBR,(.O,3)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H27 (by core_step)
  have H29 : MacroAt (n+29) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.W,1)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H28 (by core_step)
  have H30 : MacroAt (n+30) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H29 (by core_step)
  have H31 : MacroAt (n+31) ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.Z,0)::(.O,0)::(.W,2*c+1)::(.O,1)::R⟩ := .next H30 (by core_step)
  have H32 : MacroAt (n+32) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+1)::(.O,1)::R⟩ := .next H31 (by core_step)
  have H33 : MacroAt (n+33) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,0)::(.W,2*c+1)::(.O,1)::R⟩ := .next H32 (by core_step)
  have H34 : MacroAt (n+34) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.Z,0)::(.W,2*c+1)::(.O,1)::R⟩ := .next H33 (by core_step)
  have H35 : MacroAt (n+35) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,0)::(.Z,0)::(.W,2*c+1)::(.O,1)::R⟩ := .next H34 (by core_step)
  have H36 : MacroAt (n+36) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.W,2*c+1)::(.O,1)::R⟩ := .next H35 (by core_step)
  have H37 : MacroAt (n+37) ⟨.mAR,(.O,0)::(.W,2*c+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,1)::R⟩ := .next H36 (by core_step)
  have H38 : MacroAt (n+38) ⟨.mFL,(.O,0)::(.W,2*c+2)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.Z,0)::(.O,0)::R⟩ := .next H37 (by core_step)
  have H39 : MacroAt (n+39) ⟨.mBR,(.O,2)::(.W,2*c+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,(.O,0)::(.Z,0)::(.O,0)::R⟩ := .next H38 (by core_step)
  exact H39
#print axioms h452W10LiteralExit
end BB6.H452
