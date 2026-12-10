import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000
theorem h452PostW10SmallExitLiteral0 {n : Nat} (a b : Nat)
    (L : List (TokL × Nat)) (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*b+1)::L,(.W,6)::[]⟩) :
    MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*b+0)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,5)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*b+1)::L,(.O,2)::(.W,5)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+4)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*b+1)::L,(.W,0)::(.O,1)::(.W,5)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,0)::(.Z,1)::(.W,2*b+1)::L,(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*b+1)::L,(.W,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*b+1)::L,(.O,0)::(.W,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*b+1)::L,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+0)::L,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+0)::L,(.W,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mBR,(.W,1)::(.O,0)::(.W,2*b+0)::L,(.O,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*b+0)::L,(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*b+0)::L,(.O,1)::(.W,5)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*b+0)::L,(.Z,0)::(.O,0)::(.W,5)::[]⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*b+0)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,5)::[]⟩ := .next H12 (by core_step)
  exact H13
#print axioms h452PostW10SmallExitLiteral0
theorem h452PostW10SmallExitLiteral1 {n : Nat} (a b : Nat)
    (L : List (TokL × Nat)) (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*b+0)::L,(.W,10)::[]⟩) :
    MacroAt (n+14) ⟨.mEL,(.O,2)::(.W,2*b+0)::L,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*b+0)::L,(.O,2)::(.W,9)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+3)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*b+0)::L,(.W,0)::(.O,1)::(.W,9)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,0)::(.W,2*b+0)::L,(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,0)::(.W,2*b+0)::L,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,0)::(.W,2*b+0)::L,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,0)::(.W,2*b+0)::L,(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,3)::(.W,2*b+0)::L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*b+0)::L,(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,1)::(.W,2*b+0)::L,(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,4)::(.W,2*b+0)::L,(.O,0)::(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,2)::(.W,2*b+0)::L,(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,2)::(.W,2*b+0)::L,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,2)::(.W,2*b+0)::L,(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,2)::(.W,2*b+0)::L,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := .next H13 (by core_step)
  exact H14
#print axioms h452PostW10SmallExitLiteral1
end BB6.H452
