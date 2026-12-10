import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1800000
theorem h452PostW10ReturnLiteral0 {n : Nat} (a p : Nat)
    (R : List (TokR × Nat)) (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+6)::(.O,0)::(.W,0)::(.O,1)::[],(.W,2*p+14)::R⟩) :
    MacroAt (n+10) ⟨.mBR,(.O,2)::(.W,2*a+6)::(.Z,0)::(.W,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+13)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+6)::(.O,0)::(.W,0)::(.O,1)::[],(.O,2)::(.W,2*p+13)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+6)::(.O,0)::(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*p+13)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,0)::(.O,1)::[],(.W,2*a+7)::(.O,1)::(.W,2*p+13)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mEL,(.O,1)::[],(.W,0)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,2*p+13)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::[],(.W,0)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,2*p+13)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mBR,(.W,0)::[],(.O,0)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,2*p+13)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::[],(.W,2*a+7)::(.O,1)::(.W,2*p+13)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,2*a+7)::(.Z,0)::(.W,0)::[],(.O,1)::(.W,2*p+13)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,2*a+7)::(.Z,0)::(.W,0)::[],(.Z,0)::(.O,0)::(.W,2*p+13)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,2)::(.W,2*a+6)::(.Z,0)::(.W,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+13)::R⟩ := .next H9 (by core_step)
  exact H10
#print axioms h452PostW10ReturnLiteral0
theorem h452PostW10ReturnLiteral1 {n : Nat} (a p : Nat)
    (R : List (TokR × Nat)) (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+5)::(.Z,0)::(.W,0)::[],(.W,2*p+10)::R⟩) :
    MacroAt (n+29) ⟨.mBR,(.O,2)::(.W,2*a+5)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+9)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+5)::(.Z,0)::(.W,0)::[],(.O,2)::(.W,2*p+9)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+5)::(.Z,0)::(.W,0)::[],(.W,0)::(.O,1)::(.W,2*p+9)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::[],(.W,2*a+6)::(.O,1)::(.W,2*p+9)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,0)::[],(.O,0)::(.W,2*a+6)::(.O,1)::(.W,2*p+9)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::[],(.O,0)::(.W,2*a+6)::(.O,1)::(.W,2*p+9)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::[],(.Z,0)::(.W,2*a+6)::(.O,1)::(.W,2*p+9)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+6)::(.O,1)::(.W,2*p+9)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2*a+6)::(.O,1)::(.W,2*p+9)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::[],(.Z,1)::(.W,2*a+6)::(.O,1)::(.W,2*p+9)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,1)::[],(.O,0)::(.Z,1)::(.W,2*a+6)::(.O,1)::(.W,2*p+9)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::[],(.W,2*a+6)::(.O,1)::(.W,2*p+9)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::[],(.O,2)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::[],(.W,0)::(.O,1)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,[],(.W,1)::(.O,1)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mCL,[],(.O,0)::(.W,1)::(.O,1)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::[],(.O,0)::(.W,1)::(.O,1)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::[],(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H16 (by core_step)
  have H18 : MacroAt (n+18) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H17 (by core_step)
  have H19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H18 (by core_step)
  have H20 : MacroAt (n+20) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H19 (by core_step)
  have H21 : MacroAt (n+21) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H20 (by core_step)
  have H22 : MacroAt (n+22) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H21 (by core_step)
  have H23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H22 (by core_step)
  have H24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H23 (by core_step)
  have H25 : MacroAt (n+25) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H24 (by core_step)
  have H26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*a+5)::(.O,1)::(.W,2*p+9)::R⟩ := .next H25 (by core_step)
  have H27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.W,2*a+6)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*p+9)::R⟩ := .next H26 (by core_step)
  have H28 : MacroAt (n+28) ⟨.mFL,(.O,0)::(.W,2*a+6)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*p+9)::R⟩ := .next H27 (by core_step)
  have H29 : MacroAt (n+29) ⟨.mBR,(.O,2)::(.W,2*a+5)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+9)::R⟩ := .next H28 (by core_step)
  exact H29
#print axioms h452PostW10ReturnLiteral1
theorem h452PostW10ReturnLiteral2 {n : Nat} (a p : Nat)
    (R : List (TokR × Nat)) (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*p+6)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+5)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,2*p+5)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*p+5)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*a+5)::(.O,1)::(.W,2*p+5)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*a+5)::(.O,1)::(.W,2*p+5)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*p+5)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*p+5)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+5)::R⟩ := .next H6 (by core_step)
  exact H7
#print axioms h452PostW10ReturnLiteral2
theorem h452PostW10ReturnLiteral3 {n : Nat} (a p : Nat)
    (R : List (TokR × Nat)) (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*p+2)::R⟩) :
    MacroAt (n+30) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,2*p+1)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*p+1)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*a+4)::(.O,1)::(.W,2*p+1)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+1)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+1)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+1)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,1)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+1)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::[],(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+1)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::[],(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*p+1)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,2)::[],(.O,0)::(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*p+1)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,0)::[],(.W,2*a+4)::(.O,1)::(.W,2*p+1)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,0)::[],(.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,0)::[],(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mCL,[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::[],(.Z,1)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H16 (by core_step)
  have H18 : MacroAt (n+18) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,1)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H17 (by core_step)
  have H19 : MacroAt (n+19) ⟨.mBR,(.O,1)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H18 (by core_step)
  have H20 : MacroAt (n+20) ⟨.mCL,(.O,1)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H19 (by core_step)
  have H21 : MacroAt (n+21) ⟨.mEL,(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H20 (by core_step)
  have H22 : MacroAt (n+22) ⟨.mCL,(.O,0)::[],(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H21 (by core_step)
  have H23 : MacroAt (n+23) ⟨.mBR,[],(.O,1)::(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H22 (by core_step)
  have H24 : MacroAt (n+24) ⟨.mAR,(.O,0)::(.W,0)::[],(.O,1)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H23 (by core_step)
  have H25 : MacroAt (n+25) ⟨.mFL,(.O,0)::(.W,0)::[],(.Z,0)::(.O,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H24 (by core_step)
  have H26 : MacroAt (n+26) ⟨.mBR,(.O,2)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H25 (by core_step)
  have H27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::[],(.O,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H26 (by core_step)
  have H28 : MacroAt (n+28) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::[],(.Z,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H27 (by core_step)
  have H29 : MacroAt (n+29) ⟨.mBR,(.O,3)::[],(.O,0)::(.Z,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H28 (by core_step)
  have H30 : MacroAt (n+30) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H29 (by core_step)
  exact H30
#print axioms h452PostW10ReturnLiteral3
end BB6.H452
