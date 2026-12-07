set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem fFourEnter {n : Nat} (p b : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+2)::T,(.Z,0)::(.O,0)::(.W,2*b+7)::R⟩) :
    MacroAt (n+1) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+7)::R⟩ ∧ CoreShield T n 1 ∧ CoreNoEThree n 1 := by
  have p0 := coreShieldRoot h ⟨[(.O,0),(.W,3),(.Z,0),(.W,2*p+2)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.W,2*p+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+7)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,2),(.W,2),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  exact ⟨h1,p1,e1⟩

#print axioms fFourEnter

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem fFourMiddle {n : Nat} (p b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.W,2*p+2)::T,(.W,2*b+4)::(.O,1)::(.W,c+1)::R⟩) :
    MacroAt (n+32) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,c+1)::R⟩ ∧ CoreShield T n 32 ∧ CoreNoEThree n 32 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,1),(.Z,0),(.W,2*p+2)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,1)::(.Z,0)::(.W,2*p+2)::T,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,1),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,1)::(.Z,0)::(.W,2*p+2)::T,(.W,0)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,1),(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*p+2)::T,(.W,2)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,2*p+2)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,2*p+2)::T,(.O,0)::(.W,2)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,2*p+2)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*p+1)::T,(.O,0)::(.W,2)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.W,2*p+1)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*p+1)::T,(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,2*p+1)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*p)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*p)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*p)::T,(.Z,1)::(.W,2)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*p)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*p)::T,(.O,0)::(.Z,1)::(.W,2)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,3),(.W,2*p)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*p)::T,(.W,2)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*p)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*p)::T,(.O,2)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*p)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*p)::T,(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,1),(.W,2*p)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*p)::T,(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,1),(.W,2*p)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*p)::T,(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p)::T,(.O,1)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p)::T,(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,3),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,1)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.Z,0)::(.O,0)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h23 (by core_step)
  have p24 := coreShieldExtend (k := 23) h24 ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p23
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  have h25 : MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h24 (by core_step)
  have p25 := coreShieldExtend (k := 24) h25 ⟨[(.O,2),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p24
  have e25 := coreNoEThreeExtend (k := 24) h25 (by intro hm; cases hm) e24
  have h26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h25 (by core_step)
  have p26 := coreShieldExtend (k := 25) h26 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p25
  have e26 := coreNoEThreeExtend (k := 25) h26 (by intro hm; cases hm) e25
  have h27 : MacroAt (n+27) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h26 (by core_step)
  have p27 := coreShieldExtend (k := 26) h27 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p26
  have e27 := coreNoEThreeExtend (k := 26) h27 (by intro hm; cases hm) e26
  have h28 : MacroAt (n+28) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h27 (by core_step)
  have p28 := coreShieldExtend (k := 27) h28 ⟨[(.O,3),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p27
  have e28 := coreNoEThreeExtend (k := 27) h28 (by intro hm; cases hm) e27
  have h29 : MacroAt (n+29) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.W,2*b+3)::(.O,1)::(.W,c+1)::R⟩ := .next h28 (by core_step)
  have p29 := coreShieldExtend (k := 28) h29 ⟨[(.O,0),(.W,0),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p28
  have e29 := coreNoEThreeExtend (k := 28) h29 (by intro hm; cases hm) e28
  have h30 : MacroAt (n+30) ⟨.mAR,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,1)::(.W,c+1)::R⟩ := .next h29 (by core_step)
  have p30 := coreShieldExtend (k := 29) h30 ⟨[(.O,0),(.W,2*b+4),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p29
  have e30 := coreNoEThreeExtend (k := 29) h30 (by intro hm; cases hm) e29
  have h31 : MacroAt (n+31) ⟨.mFL,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.Z,0)::(.O,0)::(.W,c+1)::R⟩ := .next h30 (by core_step)
  have p31 := coreShieldExtend (k := 30) h31 ⟨[(.O,0),(.W,2*b+4),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p30
  have e31 := coreNoEThreeExtend (k := 30) h31 (by intro hm; cases hm) e30
  have h32 : MacroAt (n+32) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,c+1)::R⟩ := .next h31 (by core_step)
  have p32 := coreShieldExtend (k := 31) h32 ⟨[(.O,2),(.W,2*b+3),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p31
  have e32 := coreNoEThreeExtend (k := 31) h32 (by intro hm; cases hm) e31
  exact ⟨h32,p32,e32⟩

#print axioms fFourMiddle

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem fFourLeave {n : Nat} (p b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.W,c+1)::R⟩) :
    MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ ∧ CoreShield T n 17 ∧ CoreNoEThree n 17 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*b+1),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,2)::(.W,c)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*b+1),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.W,0)::(.O,1)::(.W,c)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*b+1),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,4)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,4),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,2),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,2),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,5)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,0)::(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,5),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.W,2*b+2)::(.O,1)::(.W,c)::R⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,3)::(.W,0)::(.Z,0)::(.W,2*p)::T,(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,3),(.W,0),(.Z,0),(.W,2*p)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p)::T,(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p)::T,(.O,1)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,3),(.Z,0),(.W,2*p)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,3),(.Z,0),(.W,2*p)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  exact ⟨h17,p17,e17⟩

#print axioms fFourLeave

def fFourCount (n : Nat) : Nat := 27*4^(n+2)

private theorem fFourCount_stencils (n : Nat) :
    1+coreCount (n+1)+32+coreCount n+7+coreCount n+17=fFourCount n := by
  have h := coreCount_formula n
  have h' := coreCount_formula (n+1)
  unfold fFourCount
  rw [Nat.pow_succ] at h'
  rw [show 4^(n+2)=4^n*16 by rw [Nat.pow_succ,Nat.pow_succ]; omega]
  omega

set_option maxHeartbeats 3500000 in
/-- The abundant F/O1-W4 phase is itself a counted loop: one ordinary
core on the full list and two on the shorter list. It removes two
from the marked odd left word and spends a charge of six on the right. -/
theorem fFourLoopOnce {n : Nat} (p b c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (hB : ClockBudget 6 (b::c::R))
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+2)::T,
      (.Z,0)::(.O,0)::(.W,b)::corePack (c::R)⟩) :
    ∃ d S, clockSweep 6 (b::c::R)=(b-6)::d::S ∧
      MacroAt (n+fFourCount R.length)
        ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p)::T,
          (.Z,0)::(.O,0)::(.W,b-6)::corePack (d::S)⟩ ∧
      CoreNoEThree n (fFourCount R.length) := by
  have hB0 := hB
  obtain ⟨hOdd,hGe,hTail⟩ := hB
  obtain ⟨x,hx⟩ : ∃ x, b=2*x+7 := ⟨(b-7)/2,by omega⟩
  subst b
  obtain ⟨b0,R0,hs0,p0⟩ := corePlanOfBudget (2*x+7) (c::R) (clockBudgetMono (by decide : 4≤6) _ hB0)
  have he0 : clockSweep 4 ((2*x+7)::c::R)=(2*x+3)::clockSweep 16 (c::R) := by
    change ((2*x+7)-4)::clockSweep 16 (c::R)=_
    congr 1 <;> omega
  rw [he0] at hs0
  obtain ⟨hb0,hR0⟩ := List.cons.inj hs0
  subst b0
  have h8 := clockBudgetSweep 16 8 (c::R) (by decide) hTail
  rw [hR0] at h8
  cases hR0' : R0 with
  | nil => rw [hR0'] at h8; exact h8.elim
  | cons c0 S0 =>
    rw [hR0'] at p0 hR0 h8
    have hl0 : S0.length=R.length := by
      have hh := clockSweep_length 16 (c::R)
      rw [hR0] at hh
      simpa using hh
    obtain ⟨c1,S1,hs1,p1⟩ := corePlanOfBudget c0 S0 (clockBudgetMono (by decide : 4≤8) _ h8)
    have hl1 : S1.length=R.length := by
      have hh := clockSweep_length 4 (c0::S0)
      rw [hs1] at hh
      simpa [hl0] using hh
    have h4 := clockBudgetSweep 4 4 (c0::S0) (by decide) h8
    rw [hs1] at h4
    obtain ⟨c2,S2,hs2,p2⟩ := corePlanOfBudget c1 S1 h4
    have hs : clockSweep 24 (c::R)=c2::S2 := by
      calc
        _ = clockSweep 4 (clockSweep 4 (clockSweep 16 (c::R))) := by rw [clockSweep_add,clockSweep_add]
        _ = _ := by rw [hR0,hs1,hs2]
    -- The initial right word must survive the first core's nudge.
    have hc0 : c0%2=1 := by cases S0 <;> exact (show c0%2=1 from by first | exact h8 | exact h8.1)
    obtain ⟨c0',rfl⟩ : ∃ t, c0=t+1 := ⟨c0-1,by omega⟩
    obtain ⟨ha,_,ea⟩ := fFourEnter p x T (corePack (c::R)) h
    obtain ⟨hb,_,eb⟩ := p0.runWithNoEThree 0 _ ((.Z,0)::(.W,2*p+2)::T) ha
    obtain ⟨hd,_,ed⟩ := fFourMiddle p x c0' T (corePack S0) hb
    obtain ⟨he,_,ee⟩ := p1.runWithNoEThree (2*x+1) _ ((.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T) hd
    obtain ⟨hf,_,ef⟩ := coreTurn (x+1) c1 1 ((.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T) (corePack S1) he
    obtain ⟨hg,_,eg⟩ := p2.runWithNoEThree (2*x) _ ((.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p)::T) hf
    obtain ⟨hh,_,eh⟩ := fFourLeave p x c2 T (corePack S2) hg
    have e1 := coreNoEThreeJoin ea eb
    have e2 := coreNoEThreeJoin e1 (by simpa [Nat.add_assoc] using ed)
    have e3 := coreNoEThreeJoin e2 (by simpa [Nat.add_assoc,hl0] using ee)
    have e4 := coreNoEThreeJoin e3 (by simpa [Nat.add_assoc,hl0] using ef)
    have e5 := coreNoEThreeJoin e4 (by simpa [Nat.add_assoc,hl0,hl1] using eg)
    have e6 := coreNoEThreeJoin e5 (by simpa [Nat.add_assoc,hl0,hl1] using eh)
    obtain hhead : (2*x+7)-6=2*x+1 := by omega
    refine ⟨c2,S2,?_,?_,?_⟩
    · change ((2*x+7)-6)::clockSweep 24 (c::R)=_
      rw [hs]
    · rw [hhead,← fFourCount_stencils]
      simpa [Nat.add_assoc,hl0,hl1,corePack] using hh
    · rw [← fFourCount_stencils]
      simpa [Nat.add_assoc,hl0,hl1] using e6

#print axioms fFourLoopOnce
set_option maxHeartbeats 3000000 in
/-- Accelerate an arbitrary number of full F/O1-W4 periods. The
budget at entry pays for all those periods, and the final marked
left width is the chosen positive odd remainder. -/
theorem fFourRepeat {n : Nat} (j p b c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (hB : ClockBudget (6*j) (b::c::R))
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+2*j)::T,
      (.Z,0)::(.O,0)::(.W,b)::corePack (c::R)⟩) :
    ∃ d e S, clockSweep (6*j) (b::c::R)=d::e::S ∧
      MacroAt (n+j*fFourCount R.length)
        ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p)::T,
          (.Z,0)::(.O,0)::(.W,d)::corePack (e::S)⟩ ∧
      CoreNoEThree n (j*fFourCount R.length) := by
  induction j generalizing n b c R with
  | zero =>
    have h0 : ∀ L, clockSweep 0 L=L := by
      intro L
      induction L with
      | nil => rfl
      | cons x L ih => cases L <;> simp [clockSweep,ih]
    exact ⟨b,c,R,h0 _,by simpa using h,by simpa using coreNoEThreeRoot h (by intro hm; cases hm)⟩
  | succ j ih =>
    have hh : ClockBudget (6+6*j) (b::c::R) := by
      simpa [Nat.mul_succ,Nat.add_comm] using hB
    have h6 := clockBudgetMono (by omega : 6≤6+6*j) _ hh
    have h0 : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*(p+j)+2)::T,
        (.Z,0)::(.O,0)::(.W,b)::corePack (c::R)⟩ := by
      simpa [Nat.mul_succ,Nat.mul_add,Nat.add_assoc] using h
    obtain ⟨d,S,hs,h1,q1⟩ := fFourLoopOnce (p+j) b c R T h6 h0
    have hS : S.length=R.length := by
      have hh := clockSweep_length 6 (b::c::R)
      rw [hs] at hh
      simpa using hh
    have hBudget := clockBudgetSweep 6 (6*j) (b::c::R) (by decide) hh
    rw [hs] at hBudget
    have h1' : MacroAt (n+fFourCount R.length)
        ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+2*j)::T,
          (.Z,0)::(.O,0)::(.W,b-6)::corePack (d::S)⟩ := by
      simpa [Nat.mul_add] using h1
    obtain ⟨u,v,U,hU,h2,q2⟩ := ih (b-6) d S hBudget h1'
    have htot : fFourCount R.length+j*fFourCount S.length=(j+1)*fFourCount R.length := by
      rw [hS,Nat.succ_mul,Nat.add_comm]
    have hclock : clockSweep (6*(j+1)) (b::c::R)=u::v::U := by
      calc
        _ = clockSweep (6*j) (clockSweep 6 (b::c::R)) := by
          rw [clockSweep_add, Nat.mul_succ, Nat.add_comm (6*j)]
        _ = _ := by rw [hs,hU]
    have h2' : MacroAt (n+(fFourCount R.length+j*fFourCount S.length))
        ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p)::T,
          (.Z,0)::(.O,0)::(.W,u)::corePack (v::U)⟩ := by simpa [Nat.add_assoc] using h2
    exact ⟨u,v,U,hclock,htot ▸ h2',htot ▸ coreNoEThreeJoin q1 q2⟩

#print axioms fFourRepeat
