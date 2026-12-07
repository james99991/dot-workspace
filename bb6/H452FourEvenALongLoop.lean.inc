set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem aLongShift {n : Nat} (p x y : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.W,2*p+3)::T,(.W,2*x+4)::(.O,1)::(.W,2*y+1)::R⟩) :
    MacroAt (n+32) ⟨.mBR,(.O,2)::(.W,2*x+3)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*y+1)::R⟩ ∧ CoreShield T n 32 ∧ CoreNoEThree n 32 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,1),(.Z,0),(.W,2*p+3)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,1)::(.Z,0)::(.W,2*p+3)::T,(.O,2)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,1),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,1)::(.Z,0)::(.W,2*p+3)::T,(.W,0)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,1),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*p+3)::T,(.W,2)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,2*p+3)::T,(.O,0)::(.W,2)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,2*p+3)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*p+2)::T,(.O,0)::(.W,2)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.W,2*p+2)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*p+2)::T,(.Z,0)::(.W,2)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,2*p+2)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*p+1)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*p+1)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+1)::T,(.Z,1)::(.W,2)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*p+1)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*p+1)::T,(.O,0)::(.Z,1)::(.W,2)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,3),(.W,2*p+1)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*p+1)::T,(.W,2)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*p+1)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*p+1)::T,(.O,2)::(.W,1)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*p+1)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*p+1)::T,(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,1),(.W,2*p+1)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*p+1)::T,(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,1),(.W,2*p+1)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*p+1)::T,(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p+1)::T,(.O,1)::(.W,1)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,1)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.W,1)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,3),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,1)::(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,1)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.O,0)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h23 (by core_step)
  have p24 := coreShieldExtend (k := 23) h24 ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p23
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  have h25 : MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h24 (by core_step)
  have p25 := coreShieldExtend (k := 24) h25 ⟨[(.O,2),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p24
  have e25 := coreNoEThreeExtend (k := 24) h25 (by intro hm; cases hm) e24
  have h26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h25 (by core_step)
  have p26 := coreShieldExtend (k := 25) h26 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p25
  have e26 := coreNoEThreeExtend (k := 25) h26 (by intro hm; cases hm) e25
  have h27 : MacroAt (n+27) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h26 (by core_step)
  have p27 := coreShieldExtend (k := 26) h27 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p26
  have e27 := coreNoEThreeExtend (k := 26) h27 (by intro hm; cases hm) e26
  have h28 : MacroAt (n+28) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h27 (by core_step)
  have p28 := coreShieldExtend (k := 27) h28 ⟨[(.O,3),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p27
  have e28 := coreNoEThreeExtend (k := 27) h28 (by intro hm; cases hm) e27
  have h29 : MacroAt (n+29) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h28 (by core_step)
  have p29 := coreShieldExtend (k := 28) h29 ⟨[(.O,0),(.W,0),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p28
  have e29 := coreNoEThreeExtend (k := 28) h29 (by intro hm; cases hm) e28
  have h30 : MacroAt (n+30) ⟨.mAR,(.O,0)::(.W,2*x+4)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,1)::(.W,2*y+1)::R⟩ := .next h29 (by core_step)
  have p30 := coreShieldExtend (k := 29) h30 ⟨[(.O,0),(.W,2*x+4),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p29
  have e30 := coreNoEThreeExtend (k := 29) h30 (by intro hm; cases hm) e29
  have h31 : MacroAt (n+31) ⟨.mFL,(.O,0)::(.W,2*x+4)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.O,0)::(.W,2*y+1)::R⟩ := .next h30 (by core_step)
  have p31 := coreShieldExtend (k := 30) h31 ⟨[(.O,0),(.W,2*x+4),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p30
  have e31 := coreNoEThreeExtend (k := 30) h31 (by intro hm; cases hm) e30
  have h32 : MacroAt (n+32) ⟨.mBR,(.O,2)::(.W,2*x+3)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*y+1)::R⟩ := .next h31 (by core_step)
  have p32 := coreShieldExtend (k := 31) h32 ⟨[(.O,2),(.W,2*x+3),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p31
  have e32 := coreNoEThreeExtend (k := 31) h32 (by intro hm; cases hm) e31
  exact ⟨h32,p32,e32⟩

#print axioms aLongShift

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem aLongLeave {n : Nat} (p x y : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*x+2)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*y+2)::R⟩) :
    MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ ∧ CoreShield T n 4 ∧ CoreNoEThree n 4 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*x+2),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*x+2)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,2)::(.W,2*y+1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*x+2),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*x+2)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,0)::(.O,1)::(.W,2*y+1)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*x+2),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*x+3)::(.O,1)::(.W,2*y+1)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  exact ⟨h4,p4,e4⟩

#print axioms aLongLeave

/-- For an arbitrary right-word list, with first width at least ten,
three compressed recursive cores realize the same A period. -/
theorem aLongLoopOnce {n : Nat} (p x c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (hB : ClockBudget 6 ((2*x+9)::c::R))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,
      (.W,2*x+9)::corePack (c::R)⟩) :
    ∃ d S, clockSweep 6 ((2*x+9)::c::R)=(2*x+3)::d::S ∧
      MacroAt (n+fFourCount R.length)
        ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,
          (.W,2*x+3)::corePack (d::S)⟩ ∧
      CoreNoEThree n (fFourCount R.length) := by
  obtain ⟨_,_,ht⟩ := hB
  obtain ⟨c0,S0,hs0,p0⟩ := corePlanOfBudget c R (clockBudgetMono (by decide : 4≤24) _ ht)
  have hl0 : S0.length=R.length := by
    have H := clockSweep_length 4 (c::R); rw [hs0] at H; simpa using H
  have B20 := clockBudgetSweep 4 20 (c::R) (by decide) ht
  rw [hs0] at B20
  have hc0 : c0%2=1 ∧ 5≤c0 := by
    cases R with
    | nil =>
      have hc : c+4=c0 := by simpa [clockSweep] using congrArg List.head? hs0
      have hh : c%2=1 := ht
      omega
    | cons h t =>
      cases S0 with
      | nil => simp at hl0
      | cons s u => exact ⟨B20.1,by have := B20.2.1; omega⟩
  obtain ⟨y,rfl⟩ : ∃ y, c0=2*y+5 := ⟨(c0-5)/2,by omega⟩
  have h4 : ClockBudget 4 ((2*x+7)::(2*y+5)::S0) := by
    exact ⟨by omega,by omega,clockBudgetMono (by decide : 16≤20) _ B20⟩
  obtain ⟨b1,R1,hs1,p1⟩ := corePlanOfBudget (2*x+7) ((2*y+5)::S0) h4
  have s1 : clockSweep 4 ((2*x+7)::(2*y+5)::S0)=(2*x+3)::clockSweep 16 ((2*y+5)::S0) := by
    change (2*x+7-4)::clockSweep 16 ((2*y+5)::S0)=_
    congr 1 <;> omega
  rw [s1] at hs1
  obtain ⟨hb1,hr1⟩ := List.cons.inj hs1
  subst b1
  have B4 := clockBudgetSweep 16 4 ((2*y+5)::S0) (by decide) B20
  rw [hr1] at B4
  cases hR1 : R1 with
  | nil => rw [hR1] at B4; exact B4.elim
  | cons c1 S1 =>
    rw [hR1] at p1 B4 hr1
    have hl1 : S1.length=R.length := by
      have H := clockSweep_length 16 ((2*y+5)::S0); rw [hr1] at H; simpa [hl0] using H
    have odd1 : c1%2=1 := by cases S1 <;> exact (show c1%2=1 from by first | exact B4 | exact B4.1)
    obtain ⟨z,rfl⟩ : ∃ z, c1=2*z+1 := ⟨c1/2,by omega⟩
    obtain ⟨c2,S2,hs2,p2⟩ := corePlanOfBudget (2*z+1) S1 B4
    have B0 := clockBudgetSweep 4 0 ((2*z+1)::S1) (by decide) B4
    rw [hs2] at B0
    have odd2 : c2%2=1 := by cases S2 <;> exact (show c2%2=1 from by first | exact B0 | exact B0.1)
    obtain ⟨u,rfl⟩ : ∃ u, c2=2*u+1 := ⟨c2/2,by omega⟩
    obtain ⟨ha,_,ea⟩ := aTwoEnter p (x+1) ((c-1)/2) T (corePack R)
      (by have hc : c%2=1 := by cases R <;> exact (show c%2=1 from by first | exact ht | exact ht.1)
          rw [show 2*((c-1)/2)+1=c by omega]
          simpa [corePack,Nat.mul_add,Nat.add_assoc] using h)
    have hpa : MacroAt (n+3) ⟨.mBR,(.O,2)::(.W,(2*x+6)+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,c)::corePack R⟩ := by
      have hc : c%2=1 := by cases R <;> exact (show c%2=1 from by first | exact ht | exact ht.1)
      rw [show c=2*((c-1)/2)+1 by omega] at ⊢
      simpa [Nat.mul_add,Nat.add_assoc] using ha
    obtain ⟨hb,_,eb⟩ := p0.runWithNoEThree (2*x+6) _
      ((.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T) hpa
    obtain ⟨hd,_,ed⟩ := aTwoTurn p (x+1) y T (corePack S0)
      (by simpa [Nat.mul_add,Nat.add_assoc] using hb)
    obtain ⟨he,_,ee⟩ := p1.runWithNoEThree 0 _ ((.Z,0)::(.W,2*p+3)::T)
      (by simpa [corePack,Nat.mul_add,Nat.add_assoc] using hd)
    obtain ⟨hf,_,ef⟩ := aLongShift p x z T (corePack S1) (by simpa [corePack] using he)
    obtain ⟨hg,_,eg⟩ := p2.runWithNoEThree (2*x+1) _
      ((.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T) hf
    obtain ⟨hh,_,eh⟩ := aLongLeave p x u T (corePack S2) hg
    have e1 := coreNoEThreeJoin ea eb
    have e2 := coreNoEThreeJoin e1 (by simpa [Nat.add_assoc] using ed)
    have e3 := coreNoEThreeJoin e2 (by simpa [Nat.add_assoc,hl0] using ee)
    have e4 := coreNoEThreeJoin e3 (by simpa [Nat.add_assoc,hl0] using ef)
    have e5 := coreNoEThreeJoin e4 (by simpa [Nat.add_assoc,hl0,hl1] using eg)
    have e6 := coreNoEThreeJoin e5 (by simpa [Nat.add_assoc,hl0,hl1] using eh)
    have count : 3+coreCount R.length+18+coreCount (R.length+1)+32+coreCount R.length+4=fFourCount R.length := by
      have P := coreCount_formula R.length
      have Q := coreCount_formula (R.length+1)
      rw [Nat.pow_succ] at Q
      unfold fFourCount
      rw [show 4^(R.length+2)=4^R.length*16 by rw [Nat.pow_succ,Nat.pow_succ]; omega]
      omega
    refine ⟨2*u+1,S2,?_,?_,?_⟩
    · change (2*x+9-6)::clockSweep 24 (c::R)=_
      rw [show 2*x+9-6=2*x+3 by omega]
      rw [show (24:Nat)=4+16+4 by decide,← clockSweep_add,← clockSweep_add,hs0,hr1,hs2]
    · rw [←count]
      simpa [Nat.add_assoc,hl0,hl1,corePack] using hh
    · rw [←count]
      simpa [Nat.add_assoc,hl0,hl1] using e6

#print axioms aLongLoopOnce

/-- The same period can be batched at any depth, with a final first
right word of at least four and a positive even marked left word. -/
theorem aLongRepeat {n : Nat} (j p x c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (hB : ClockBudget (6*j) ((2*x+6*j+3)::c::R))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2*j+1)::T,
      (.W,2*x+6*j+3)::corePack (c::R)⟩) :
    ∃ d S, clockSweep (6*j) ((2*x+6*j+3)::c::R)=(2*x+3)::d::S ∧
      MacroAt (n+j*fFourCount R.length)
        ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,
          (.W,2*x+3)::corePack (d::S)⟩ ∧
      CoreNoEThree n (j*fFourCount R.length) := by
  induction j generalizing n c R with
  | zero =>
    have h0 : ∀ L, clockSweep 0 L=L := by
      intro L
      induction L with
      | nil => rfl
      | cons b L ih => cases L <;> simp [clockSweep,ih]
    simp at h
    exact ⟨c,R,by simp [h0],by simpa using h,
      by simpa using coreNoEThreeRoot h (by intro hm; cases hm)⟩
  | succ j ih =>
    have hL : 2*(p+j)+3=2*p+2*(j+1)+1 := by omega
    have hR : 2*(x+3*j)+9=2*x+6*(j+1)+3 := by omega
    have hB' : ClockBudget (6+6*j) ((2*(x+3*j)+9)::c::R) := by
      rw [hR,show 6+6*j=6*(j+1) by omega]
      exact hB
    obtain ⟨d,S,hs,h1,q1⟩ := aLongLoopOnce (p+j) (x+3*j) c R T
      (clockBudgetMono (by omega : 6≤6+6*j) _ hB') (by rwa [hL,hR])
    have hS : S.length=R.length := by
      have hh := clockSweep_length 6 ((2*(x+3*j)+9)::c::R)
      rw [hs] at hh
      simpa using hh
    have hBudget := clockBudgetSweep 6 (6*j) _ (by decide) hB'
    rw [hs,show 2*(x+3*j)+3=2*x+6*j+3 by omega] at hBudget
    obtain ⟨u,U,hU,h2,q2⟩ := ih d S hBudget (by
      rw [←show 2*(x+3*j)+3=2*x+6*j+3 by omega,←show 2*(p+j)+1=2*p+2*j+1 by omega]
      exact h1)
    have htot : fFourCount R.length+j*fFourCount S.length=(j+1)*fFourCount R.length := by
      rw [hS,Nat.succ_mul,Nat.add_comm]
    have hclock : clockSweep (6*(j+1)) ((2*x+6*(j+1)+3)::c::R)=(2*x+3)::u::U := by
      rw [←hR,show 6*(j+1)=6+6*j by omega,←clockSweep_add,hs,
        show 2*(x+3*j)+3=2*x+6*j+3 by omega,hU]
    have h2' : MacroAt (n+(fFourCount R.length+j*fFourCount S.length))
        ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,
          (.W,2*x+3)::corePack (u::U)⟩ := by simpa [Nat.add_assoc] using h2
    exact ⟨u,U,hclock,htot ▸ h2',htot ▸ coreNoEThreeJoin q1 q2⟩

#print axioms aLongRepeat
