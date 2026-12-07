set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem aOddEnter {n : Nat} (p b : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,1)::(.W,2*b+1)::[]⟩) :
    MacroAt (n+32) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+3)::[]⟩ ∧ CoreShield T n 32 ∧ CoreNoEThree n 32 := by
  have p0 := coreShieldRoot h ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,2),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.W,2*b+1)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.Z,0)::(.W,2*b+1)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.Z,0)::(.W,2*b+1)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,3),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.W,2*b+1)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,0),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mAR,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,0),(.W,2*b+2),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mBR,(.O,1)::(.W,2*b+2)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,1),(.W,2*b+2),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mCL,(.O,1)::(.W,2*b+2)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,1),(.W,2*b+2),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mEL,(.W,2*b+2)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.W,0)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.W,2*b+2),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by rintro _ ⟨_,he⟩; cases he) e9
  have h11 : MacroAt (n+11) ⟨.mEL,(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.W,2*b+3)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by rintro _ ⟨_,he⟩; cases he) e10
  have h12 : MacroAt (n+12) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.W,2*b+3)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,0),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mAR,(.O,0)::(.W,2*b+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.O,0),(.W,2*b+3),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by intro hm; cases hm) e12
  have h14 : MacroAt (n+14) ⟨.mBR,(.O,1)::(.W,2*b+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,1),(.W,2*b+3),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by intro hm; cases hm) e13
  have h15 : MacroAt (n+15) ⟨.mCL,(.O,1)::(.W,2*b+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,1),(.W,2*b+3),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mEL,(.W,2*b+3)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.W,0)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.W,2*b+3),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by rintro _ ⟨_,he⟩; cases he) e15
  have h17 : MacroAt (n+17) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.W,2*b+4)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by rintro _ ⟨_,he⟩; cases he) e16
  have h18 : MacroAt (n+18) ⟨.mCL,(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.W,2*b+4)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.W,2*b+4)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.Z,0)::(.W,2*b+4)::[]⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,4)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+4)::[]⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,4),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.Z,0)::(.W,2*b+4)::[]⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,0),(.W,0),(.O,2),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.Z,1)::(.W,2*b+4)::[]⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,0),(.W,0),(.O,2),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mBR,(.O,5)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.Z,1)::(.W,2*b+4)::[]⟩ := .next h23 (by core_step)
  have p24 := coreShieldExtend (k := 23) h24 ⟨[(.O,5),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p23
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  have h25 : MacroAt (n+25) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.W,2*b+4)::[]⟩ := .next h24 (by core_step)
  have p25 := coreShieldExtend (k := 24) h25 ⟨[(.O,1),(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p24
  have e25 := coreNoEThreeExtend (k := 24) h25 (by intro hm; cases hm) e24
  have h26 : MacroAt (n+26) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.O,2)::(.W,2*b+3)::[]⟩ := .next h25 (by core_step)
  have p26 := coreShieldExtend (k := 25) h26 ⟨[(.O,1),(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p25
  have e26 := coreNoEThreeExtend (k := 25) h26 (by intro hm; cases hm) e25
  have h27 : MacroAt (n+27) ⟨.mEL,(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.W,0)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h26 (by core_step)
  have p27 := coreShieldExtend (k := 26) h27 ⟨[(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p26
  have e27 := coreNoEThreeExtend (k := 26) h27 (by rintro _ ⟨_,he⟩; cases he) e26
  have h28 : MacroAt (n+28) ⟨.mEL,(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,(.W,1)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h27 (by core_step)
  have p28 := coreShieldExtend (k := 27) h28 ⟨[(.O,3),(.W,0),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p27
  have e28 := coreNoEThreeExtend (k := 27) h28 (by rintro _ ⟨_,he⟩; cases he) e27
  have h29 : MacroAt (n+29) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p+2)::T,(.W,1)::(.O,1)::(.W,2*b+3)::[]⟩ := .next h28 (by core_step)
  have p29 := coreShieldExtend (k := 28) h29 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p28
  have e29 := coreNoEThreeExtend (k := 28) h29 (by intro hm; cases hm) e28
  have h30 : MacroAt (n+30) ⟨.mAR,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+2)::T,(.O,1)::(.W,2*b+3)::[]⟩ := .next h29 (by core_step)
  have p30 := coreShieldExtend (k := 29) h30 ⟨[(.O,0),(.W,3),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p29
  have e30 := coreNoEThreeExtend (k := 29) h30 (by intro hm; cases hm) e29
  have h31 : MacroAt (n+31) ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+2)::T,(.Z,0)::(.O,0)::(.W,2*b+3)::[]⟩ := .next h30 (by core_step)
  have p31 := coreShieldExtend (k := 30) h31 ⟨[(.O,0),(.W,3),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p30
  have e31 := coreNoEThreeExtend (k := 30) h31 (by intro hm; cases hm) e30
  have h32 : MacroAt (n+32) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+3)::[]⟩ := .next h31 (by core_step)
  have p32 := coreShieldExtend (k := 31) h32 ⟨[(.O,2),(.W,2),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p31
  have e32 := coreNoEThreeExtend (k := 31) h32 (by intro hm; cases hm) e31
  exact ⟨h32,p32,e32⟩

#print axioms aOddEnter

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem aOddLeave {n : Nat} (p b : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.W,2*p+2)::T,(.W,2*b+6)::[]⟩) :
    MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,1)::(.W,2*b+5)::[]⟩ ∧ CoreShield T n 23 ∧ CoreNoEThree n 23 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,1),(.Z,0),(.W,2*p+2)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,1)::(.Z,0)::(.W,2*p+2)::T,(.O,2)::(.W,2*b+5)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,1),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,1)::(.Z,0)::(.W,2*p+2)::T,(.W,0)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,1),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*p+2)::T,(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,2*p+2)::T,(.O,0)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,2*p+2)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*p+1)::T,(.O,0)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.W,2*p+1)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*p+1)::T,(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,2*p+1)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*p)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*p)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*p)::T,(.Z,1)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*p)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*p)::T,(.O,0)::(.Z,1)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,3),(.W,2*p)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*p)::T,(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*p)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*p)::T,(.O,2)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*p)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*p)::T,(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,1),(.W,2*p)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*p)::T,(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,1),(.W,2*p)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*p)::T,(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p)::T,(.O,1)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p)::T,(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,3),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,1)::(.W,2*b+5)::[]⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  exact ⟨h23,p23,e23⟩

#print axioms aOddLeave

theorem aOddLoopOnce {n : Nat} (p b : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2)::T,
      [(.O,1),(.W,2*b+1)]⟩) :
    MacroAt (n+108) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,
      [(.O,1),(.W,2*b+7)]⟩ ∧ CoreNoEThree n 108 := by
  obtain ⟨h0,_,e0⟩ := aOddEnter p b T h
  have B := (CorePlan.last (b+1)).runWithNoEThree 0 (n+32) ((.Z,0)::(.W,2*p+2)::T)
  have BP := B (by simpa [Nat.mul_add,Nat.add_assoc] using h0)
  obtain ⟨h1,_,e1⟩ := BP
  obtain ⟨h2,_,e2⟩ := aOddLeave p (b+1) T (by simpa [Nat.mul_add,Nat.add_assoc] using h1)
  have E := coreNoEThreeJoin (coreNoEThreeJoin e0 e1) (by simpa [Nat.add_assoc] using e2)
  exact ⟨by simpa [Nat.add_assoc,Nat.mul_add] using h2,E⟩

/-- An odd left word provides fuel for a second, one-word A batch.
It leaves the entire left suffix unaltered and never visits E/O3. -/
theorem aOddRepeat {n : Nat} (j p b : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2*j)::T,
      [(.O,1),(.W,2*b+1)]⟩) :
    MacroAt (n+108*j) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,
      [(.O,1),(.W,2*b+6*j+1)]⟩ ∧ CoreNoEThree n (108*j) := by
  induction j generalizing n b with
  | zero =>
    exact ⟨by simpa using h,by simpa using coreNoEThreeRoot h (by intro hm; cases hm)⟩
  | succ j ih =>
    have h' : MacroAt n ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*(p+j)+2)::T,
        [(.O,1),(.W,2*b+1)]⟩ := by
      rw [show 2*(p+j)+2=2*p+2*(j+1) by omega]
      exact h
    obtain ⟨h0,e0⟩ := aOddLoopOnce (p+j) b T h'
    have h0' : MacroAt (n+108) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2*j)::T,
        [(.O,1),(.W,2*(b+3)+1)]⟩ := by
      rw [show 2*p+2*j=2*(p+j) by omega, show 2*(b+3)+1=2*b+7 by omega]
      exact h0
    obtain ⟨h1,e1⟩ := ih (b+3) h0'
    constructor
    · rw [show n+108*(j+1)=n+108+108*j by omega,
        show 2*b+6*(j+1)+1=2*(b+3)+6*j+1 by omega]
      exact h1
    · have E := coreNoEThreeJoin e0 e1
      rw [show 108*(j+1)=108+108*j by omega]
      exact E

#print axioms aOddLoopOnce
#print axioms aOddRepeat
