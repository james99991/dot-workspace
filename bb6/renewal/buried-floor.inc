theorem bBuriedFloorLink0 {n : Nat} (a0 a1 : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a0+4)::(.O,1)::(.W,1)::T,(.W,2*a1+2)::(.O,1)::Q⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a0+4)::(.Z,0)::(.W,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+1)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a0+4)::(.O,1)::(.W,1)::T,(.O,2)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a0+4)::(.O,1)::(.W,1)::T,(.W,0)::(.O,1)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,1)::T,(.W,2*a0+5)::(.O,1)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::T,(.W,2*a0+5)::(.O,1)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*a0+5)::(.Z,0)::(.W,1)::T,(.O,1)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*a0+5)::(.Z,0)::(.W,1)::T,(.Z,0)::(.O,0)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a0+4)::(.Z,0)::(.W,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h6 (by core_step)
  exact h7
#print axioms bBuriedFloorLink0

theorem bBuriedFloorLink1 {n : Nat} (a0 a1 a2 : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a1+3)::T,(.W,2*a2+2)::(.O,1)::Q⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*a1+5)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a1+3)::T,(.O,2)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a0+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a1+3)::T,(.W,0)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,2*a1+3)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,1)::(.W,2*a1+3)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,2*a1+3)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,2*a1+3)::T,(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,4)::(.W,2*a1+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,2*a1+3)::T,(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,2*a1+3)::T,(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,5)::(.W,2*a1+3)::T,(.O,0)::(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,2*a1+3)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,2*a1+3)::T,(.O,2)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,3)::(.W,2*a1+3)::T,(.W,0)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,3)::(.W,2*a1+3)::T,(.W,1)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,2*a1+4)::T,(.W,1)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,2*a1+6)::T,(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,2*a1+6)::T,(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*a1+5)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h17 (by core_step)
  exact h18
#print axioms bBuriedFloorLink1

theorem bBuriedFloorLink2 {n : Nat} (a0 a1 : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a0+4)::(.O,1)::(.W,0)::T,(.W,2*a1+2)::(.O,1)::Q⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a0+4)::(.Z,0)::(.W,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+1)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a0+4)::(.O,1)::(.W,0)::T,(.O,2)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a0+4)::(.O,1)::(.W,0)::T,(.W,0)::(.O,1)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,0)::T,(.W,2*a0+5)::(.O,1)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::T,(.W,2*a0+5)::(.O,1)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*a0+5)::(.Z,0)::(.W,0)::T,(.O,1)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*a0+5)::(.Z,0)::(.W,0)::T,(.Z,0)::(.O,0)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a0+4)::(.Z,0)::(.W,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+1)::(.O,1)::Q⟩ := .next h6 (by core_step)
  exact h7
#print axioms bBuriedFloorLink2

theorem bBuriedFloorLink3 {n : Nat} (a0 a1 a2 a3 : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+4)::T,(.W,2*a3+2)::(.O,1)::Q⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+4)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+4)::T,(.O,2)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+4)::T,(.W,0)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+4)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+4)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+4)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+4)::T,(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+4)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+4)::T,(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+4)::T,(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,1)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+4)::T,(.O,0)::(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,2*a1+4)::(.O,1)::(.W,2*a2+4)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,2*a1+4)::(.O,1)::(.W,2*a2+4)::T,(.O,2)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,2*a1+4)::(.O,1)::(.W,2*a2+4)::T,(.W,0)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*a2+4)::T,(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a2+4)::T,(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,2*a1+5)::(.Z,0)::(.W,2*a2+4)::T,(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,2*a1+5)::(.Z,0)::(.W,2*a2+4)::T,(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+4)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h17 (by core_step)
  exact h18
#print axioms bBuriedFloorLink3

theorem bBuriedFloorLink4 {n : Nat} (a0 a1 a2 : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,2*a1+4)::T,(.W,2*a2+2)::(.O,1)::Q⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a1+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,2*a1+4)::T,(.O,2)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a0+3)::(.Z,0)::(.W,2*a1+4)::T,(.W,0)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*a1+4)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,2*a1+4)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*a1+3)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*a1+3)::T,(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a1+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a1+2)::T,(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a1+2)::T,(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*a1+2)::T,(.O,0)::(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*a1+2)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*a1+2)::T,(.O,2)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*a1+2)::T,(.W,0)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*a1+2)::T,(.W,1)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a1+2)::T,(.W,1)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a1+2)::T,(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a1+2)::T,(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a1+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h17 (by core_step)
  exact h18
#print axioms bBuriedFloorLink4

theorem bBuriedFloorLink5 {n : Nat} (a0 a1 a2 a3 : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+3)::T,(.W,2*a3+2)::(.O,1)::Q⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+3)::T,(.O,2)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+3)::T,(.W,0)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+3)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+3)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+3)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+3)::T,(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+3)::T,(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+3)::T,(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,1)::(.W,2*a1+3)::(.O,1)::(.W,2*a2+3)::T,(.O,0)::(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,2*a1+4)::(.O,1)::(.W,2*a2+3)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,2*a1+4)::(.O,1)::(.W,2*a2+3)::T,(.O,2)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,2*a1+4)::(.O,1)::(.W,2*a2+3)::T,(.W,0)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*a2+3)::T,(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a2+3)::T,(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,2*a1+5)::(.Z,0)::(.W,2*a2+3)::T,(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,2*a1+5)::(.Z,0)::(.W,2*a2+3)::T,(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h17 (by core_step)
  exact h18
#print axioms bBuriedFloorLink5

theorem bBuriedFloorLink6 {n : Nat} (a0 a1 a2 : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,2*a1+3)::T,(.W,2*a2+2)::(.O,1)::Q⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a1+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,2*a1+3)::T,(.O,2)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a0+3)::(.Z,0)::(.W,2*a1+3)::T,(.W,0)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*a1+3)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,2*a1+3)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*a1+2)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*a1+2)::T,(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a1+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a1+1)::T,(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a1+1)::T,(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*a1+1)::T,(.O,0)::(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*a1+1)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*a1+1)::T,(.O,2)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*a1+1)::T,(.W,0)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*a1+1)::T,(.W,1)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a1+1)::T,(.W,1)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a1+1)::T,(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a1+1)::T,(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a1+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a0+3)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h17 (by core_step)
  exact h18
#print axioms bBuriedFloorLink6

theorem bBuriedFloorLink7 {n : Nat} (a0 a1 a2 : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a1+3)::T,(.W,2*a2+2)::(.O,1)::Q⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a0+4)::(.Z,0)::(.W,2*a1+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a2+1)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a1+3)::T,(.O,2)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a0+4)::(.O,1)::(.W,2*a1+3)::T,(.W,0)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,2*a1+3)::T,(.W,2*a0+5)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a1+3)::T,(.W,2*a0+5)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*a0+5)::(.Z,0)::(.W,2*a1+3)::T,(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*a0+5)::(.Z,0)::(.W,2*a1+3)::T,(.Z,0)::(.O,0)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a0+4)::(.Z,0)::(.W,2*a1+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h6 (by core_step)
  exact h7
#print axioms bBuriedFloorLink7

theorem bBuriedFloorLink8 {n : Nat} (a0 a1 a2 a3 : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.W,2*a3+2)::(.O,1)::Q⟩) :
    MacroAt (n+29) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a2+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.O,2)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.W,0)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,0)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,1)::(.W,2*a1+4)::(.Z,0)::(.W,2*a2+3)::T,(.O,0)::(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,2*a1+5)::(.Z,0)::(.W,2*a2+3)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,2*a1+5)::(.Z,0)::(.W,2*a2+3)::T,(.O,2)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,2*a1+5)::(.Z,0)::(.W,2*a2+3)::T,(.W,0)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,(.Z,0)::(.W,2*a2+3)::T,(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mCL,(.W,2*a2+3)::T,(.O,0)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,2)::(.W,2*a2+2)::T,(.O,0)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,2)::(.W,2*a2+2)::T,(.Z,0)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*a2+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h17 (by core_step)
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a2+1)::T,(.O,0)::(.Z,0)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h18 (by core_step)
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a2+1)::T,(.Z,1)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h19 (by core_step)
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,2*a2+1)::T,(.O,0)::(.Z,1)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h20 (by core_step)
  have h22 : MacroAt (n+22) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*a2+1)::T,(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h21 (by core_step)
  have h23 : MacroAt (n+23) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*a2+1)::T,(.O,2)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h22 (by core_step)
  have h24 : MacroAt (n+24) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*a2+1)::T,(.W,0)::(.O,1)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h23 (by core_step)
  have h25 : MacroAt (n+25) ⟨.mEL,(.O,1)::(.W,2*a2+1)::T,(.W,1)::(.O,1)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h24 (by core_step)
  have h26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a2+1)::T,(.W,1)::(.O,1)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h25 (by core_step)
  have h27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a2+1)::T,(.O,1)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h26 (by core_step)
  have h28 : MacroAt (n+28) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a2+1)::T,(.Z,0)::(.O,0)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h27 (by core_step)
  have h29 : MacroAt (n+29) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a2+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a3+1)::(.O,1)::Q⟩ := .next h28 (by core_step)
  exact h29
#print axioms bBuriedFloorLink8

theorem bBuriedFloorLink9 {n : Nat} (a0 a1 a2 : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a1+4)::T,(.W,2*a2+2)::(.O,1)::Q⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a0+4)::(.Z,0)::(.W,2*a1+4)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a2+1)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a1+4)::T,(.O,2)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a0+4)::(.O,1)::(.W,2*a1+4)::T,(.W,0)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,2*a1+4)::T,(.W,2*a0+5)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a1+4)::T,(.W,2*a0+5)::(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*a0+5)::(.Z,0)::(.W,2*a1+4)::T,(.O,1)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*a0+5)::(.Z,0)::(.W,2*a1+4)::T,(.Z,0)::(.O,0)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a0+4)::(.Z,0)::(.W,2*a1+4)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a2+1)::(.O,1)::Q⟩ := .next h6 (by core_step)
  exact h7
#print axioms bBuriedFloorLink9

theorem bBuriedFloorLink10 {n : Nat} (a0 a1 a2 a3 a4 : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.W,2*a4+2)::(.O,1)::Q⟩) :
    MacroAt (n+29) ⟨.mBR,(.O,2)::(.W,2*a2+4)::(.Z,0)::(.W,2*a3+4)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := by
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,2)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h0 (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a0+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.W,0)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*a1+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,0)::(.W,2*a1+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,0)::(.Z,0)::(.W,2*a0+4)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,1)::(.W,2*a1+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,0)::(.Z,1)::(.W,2*a0+4)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,2*a1+5)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.W,2*a0+4)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,2*a1+5)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,2)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,2*a1+5)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.W,0)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,0)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,0)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.Z,0)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h17 (by core_step)
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,0)::(.Z,0)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h18 (by core_step)
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.Z,1)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h19 (by core_step)
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,1)::(.W,2*a2+3)::(.O,1)::(.W,2*a3+4)::T,(.O,0)::(.Z,1)::(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h20 (by core_step)
  have h22 : MacroAt (n+22) ⟨.mBR,(.O,1)::(.W,2*a2+4)::(.O,1)::(.W,2*a3+4)::T,(.W,2*a1+6)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h21 (by core_step)
  have h23 : MacroAt (n+23) ⟨.mCL,(.O,1)::(.W,2*a2+4)::(.O,1)::(.W,2*a3+4)::T,(.O,2)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h22 (by core_step)
  have h24 : MacroAt (n+24) ⟨.mEL,(.W,2*a2+4)::(.O,1)::(.W,2*a3+4)::T,(.W,0)::(.O,1)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h23 (by core_step)
  have h25 : MacroAt (n+25) ⟨.mEL,(.O,1)::(.W,2*a3+4)::T,(.W,2*a2+5)::(.O,1)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h24 (by core_step)
  have h26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a3+4)::T,(.W,2*a2+5)::(.O,1)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h25 (by core_step)
  have h27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.W,2*a2+5)::(.Z,0)::(.W,2*a3+4)::T,(.O,1)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h26 (by core_step)
  have h28 : MacroAt (n+28) ⟨.mFL,(.O,0)::(.W,2*a2+5)::(.Z,0)::(.W,2*a3+4)::T,(.Z,0)::(.O,0)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h27 (by core_step)
  have h29 : MacroAt (n+29) ⟨.mBR,(.O,2)::(.W,2*a2+4)::(.Z,0)::(.W,2*a3+4)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a1+5)::(.O,1)::(.W,2*a0+3)::(.O,1)::(.W,2*a4+1)::(.O,1)::Q⟩ := .next h28 (by core_step)
  exact h29
#print axioms bBuriedFloorLink10

