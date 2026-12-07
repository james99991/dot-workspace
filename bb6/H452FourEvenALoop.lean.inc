set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem aTwoEnter {n : Nat} (p b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,2*b+7)::(.O,1)::(.W,2*c+1)::R⟩) :
    MacroAt (n+3) ⟨.mBR,(.O,2)::(.W,2*b+6)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ ∧ CoreShield T n 3 ∧ CoreNoEThree n 3 := by
  have p0 := coreShieldRoot h ⟨[(.O,0),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,2*b+7)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,1)::(.W,2*c+1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.W,2*b+7),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,2*b+7)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.W,2*b+7),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,2)::(.W,2*b+6)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+1)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,2),(.W,2*b+6),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  exact ⟨h3,p3,e3⟩

#print axioms aTwoEnter

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem aTwoTurn {n : Nat} (p b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+5)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,2*c+6)::R⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::(.O,1)::(.W,2*c+5)::R⟩ ∧ CoreShield T n 18 ∧ CoreNoEThree n 18 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*b+5),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+5)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,2)::(.W,2*c+5)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*b+5),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+5)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,0)::(.O,1)::(.W,2*c+5)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*b+5),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,2*b+6)::(.O,1)::(.W,2*c+5)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.W,2*b+6)::(.O,1)::(.W,2*c+5)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.W,2*b+6)::(.O,1)::(.W,2*c+5)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.Z,0)::(.W,2*b+6)::(.O,1)::(.W,2*c+5)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,4)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+6)::(.O,1)::(.W,2*c+5)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,4),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,0)::(.W,2*b+6)::(.O,1)::(.W,2*c+5)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,2),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.Z,1)::(.W,2*b+6)::(.O,1)::(.W,2*c+5)::R⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,2),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,5)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,1)::(.W,2*b+6)::(.O,1)::(.W,2*c+5)::R⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,5),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,2*b+6)::(.O,1)::(.W,2*c+5)::R⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,2)::(.W,2*b+5)::(.O,1)::(.W,2*c+5)::R⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,0)::(.O,1)::(.W,2*b+5)::(.O,1)::(.W,2*c+5)::R⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,1)::(.O,1)::(.W,2*b+5)::(.O,1)::(.W,2*c+5)::R⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,3),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p+3)::T,(.W,1)::(.O,1)::(.W,2*b+5)::(.O,1)::(.W,2*c+5)::R⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+3)::T,(.O,1)::(.W,2*b+5)::(.O,1)::(.W,2*c+5)::R⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,3),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+3)::T,(.Z,0)::(.O,0)::(.W,2*b+5)::(.O,1)::(.W,2*c+5)::R⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,3),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::(.O,1)::(.W,2*c+5)::R⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,2),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  exact ⟨h18,p18,e18⟩

#print axioms aTwoTurn

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem aTwoShift {n : Nat} (p b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.W,2*p+3)::T,(.W,2*b+2)::(.O,1)::(.W,2*c+21)::R⟩) :
    MacroAt (n+32) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+21)::R⟩ ∧ CoreShield T n 32 ∧ CoreNoEThree n 32 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,1),(.Z,0),(.W,2*p+3)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,1)::(.Z,0)::(.W,2*p+3)::T,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,1),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,1)::(.Z,0)::(.W,2*p+3)::T,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,1),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*p+3)::T,(.W,2)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,2*p+3)::T,(.O,0)::(.W,2)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,2*p+3)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*p+2)::T,(.O,0)::(.W,2)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.W,2*p+2)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*p+2)::T,(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,2*p+2)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*p+1)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*p+1)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+1)::T,(.Z,1)::(.W,2)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*p+1)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*p+1)::T,(.O,0)::(.Z,1)::(.W,2)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,3),(.W,2*p+1)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*p+1)::T,(.W,2)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*p+1)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*p+1)::T,(.O,2)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*p+1)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*p+1)::T,(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,1),(.W,2*p+1)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*p+1)::T,(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,1),(.W,2*p+1)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*p+1)::T,(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p+1)::T,(.O,1)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,3),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h23 (by core_step)
  have p24 := coreShieldExtend (k := 23) h24 ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p23
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  have h25 : MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h24 (by core_step)
  have p25 := coreShieldExtend (k := 24) h25 ⟨[(.O,2),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p24
  have e25 := coreNoEThreeExtend (k := 24) h25 (by intro hm; cases hm) e24
  have h26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h25 (by core_step)
  have p26 := coreShieldExtend (k := 25) h26 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p25
  have e26 := coreNoEThreeExtend (k := 25) h26 (by intro hm; cases hm) e25
  have h27 : MacroAt (n+27) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h26 (by core_step)
  have p27 := coreShieldExtend (k := 26) h27 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p26
  have e27 := coreNoEThreeExtend (k := 26) h27 (by intro hm; cases hm) e26
  have h28 : MacroAt (n+28) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h27 (by core_step)
  have p28 := coreShieldExtend (k := 27) h28 ⟨[(.O,3),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p27
  have e28 := coreNoEThreeExtend (k := 27) h28 (by intro hm; cases hm) e27
  have h29 : MacroAt (n+29) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*b+1)::(.O,1)::(.W,2*c+21)::R⟩ := .next h28 (by core_step)
  have p29 := coreShieldExtend (k := 28) h29 ⟨[(.O,0),(.W,0),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p28
  have e29 := coreNoEThreeExtend (k := 28) h29 (by intro hm; cases hm) e28
  have h30 : MacroAt (n+30) ⟨.mAR,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,1)::(.W,2*c+21)::R⟩ := .next h29 (by core_step)
  have p30 := coreShieldExtend (k := 29) h30 ⟨[(.O,0),(.W,2*b+2),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p29
  have e30 := coreNoEThreeExtend (k := 29) h30 (by intro hm; cases hm) e29
  have h31 : MacroAt (n+31) ⟨.mFL,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.O,0)::(.W,2*c+21)::R⟩ := .next h30 (by core_step)
  have p31 := coreShieldExtend (k := 30) h31 ⟨[(.O,0),(.W,2*b+2),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p30
  have e31 := coreNoEThreeExtend (k := 30) h31 (by intro hm; cases hm) e30
  have h32 : MacroAt (n+32) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+21)::R⟩ := .next h31 (by core_step)
  have p32 := coreShieldExtend (k := 31) h32 ⟨[(.O,2),(.W,2*b+1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p31
  have e32 := coreNoEThreeExtend (k := 31) h32 (by intro hm; cases hm) e31
  exact ⟨h32,p32,e32⟩

#print axioms aTwoShift

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem aTwoSmallFinish {n : Nat} (p c : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+21)::[]⟩) :
    MacroAt (n+53) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+26)::[]⟩ ∧ CoreShield T n 53 ∧ CoreNoEThree n 53 := by
  have p0 := coreShieldRoot h ⟨[(.O,2),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,2*c+21)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.W,2*c+21)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,2*c+21)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,3),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+21)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.W,0),(.O,1),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*c+22)::(.O,1)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,2*c+22),(.O,1),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mBR,(.O,1)::(.W,2*c+22)::(.O,1)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,1),(.W,2*c+22),(.O,1),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mCL,(.O,1)::(.W,2*c+22)::(.O,1)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,1),(.W,2*c+22),(.O,1),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mEL,(.W,2*c+22)::(.O,1)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,0)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.W,2*c+22),(.O,1),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by rintro _ ⟨_,he⟩; cases he) e7
  have h9 : MacroAt (n+9) ⟨.mEL,(.O,1)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+23)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,1),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by rintro _ ⟨_,he⟩; cases he) e8
  have h10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+23)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,0),(.Z,0),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*c+23)::(.Z,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,0),(.W,2*c+23),(.Z,0),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mBR,(.O,1)::(.W,2*c+23)::(.Z,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,2*c+23),(.Z,0),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mCL,(.O,1)::(.W,2*c+23)::(.Z,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.O,1),(.W,2*c+23),(.Z,0),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by intro hm; cases hm) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.W,2*c+23)::(.Z,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,0)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.W,2*c+23),(.Z,0),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+24)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.Z,0),(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by rintro _ ⟨_,he⟩; cases he) e14
  have h16 : MacroAt (n+16) ⟨.mCL,(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,2*c+24)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.W,1),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,2*c+24)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,2),(.W,0),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.W,2*c+24)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,0),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mBR,(.O,4)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*c+24)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,4),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,2*c+24)::[]⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.W,0),(.O,2),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,1)::(.W,2*c+24)::[]⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,0),(.W,0),(.O,2),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mBR,(.O,5)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,1)::(.W,2*c+24)::[]⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,5),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+24)::[]⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,1),(.W,0),(.O,3),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,2)::(.W,2*c+23)::[]⟩ := .next h23 (by core_step)
  have p24 := coreShieldExtend (k := 23) h24 ⟨[(.O,1),(.W,0),(.O,3),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p23
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  have h25 : MacroAt (n+25) ⟨.mEL,(.W,0)::(.O,3)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,0)::(.O,1)::(.W,2*c+23)::[]⟩ := .next h24 (by core_step)
  have p25 := coreShieldExtend (k := 24) h25 ⟨[(.W,0),(.O,3),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p24
  have e25 := coreNoEThreeExtend (k := 24) h25 (by rintro _ ⟨_,he⟩; cases he) e24
  have h26 : MacroAt (n+26) ⟨.mEL,(.O,3)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,1)::(.O,1)::(.W,2*c+23)::[]⟩ := .next h25 (by core_step)
  have p26 := coreShieldExtend (k := 25) h26 ⟨[(.O,3),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p25
  have e26 := coreNoEThreeExtend (k := 25) h26 (by rintro _ ⟨_,he⟩; cases he) e25
  have h27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,1)::(.O,1)::(.W,2*c+23)::[]⟩ := .next h26 (by core_step)
  have p27 := coreShieldExtend (k := 26) h27 ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p26
  have e27 := coreNoEThreeExtend (k := 26) h27 (by intro hm; cases hm) e26
  have h28 : MacroAt (n+28) ⟨.mAR,(.O,0)::(.W,4)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,1)::(.W,2*c+23)::[]⟩ := .next h27 (by core_step)
  have p28 := coreShieldExtend (k := 27) h28 ⟨[(.O,0),(.W,4),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p27
  have e28 := coreNoEThreeExtend (k := 27) h28 (by intro hm; cases hm) e27
  have h29 : MacroAt (n+29) ⟨.mFL,(.O,0)::(.W,4)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.O,0)::(.W,2*c+23)::[]⟩ := .next h28 (by core_step)
  have p29 := coreShieldExtend (k := 28) h29 ⟨[(.O,0),(.W,4),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p28
  have e29 := coreNoEThreeExtend (k := 28) h29 (by intro hm; cases hm) e28
  have h30 : MacroAt (n+30) ⟨.mBR,(.O,2)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*c+23)::[]⟩ := .next h29 (by core_step)
  have p30 := coreShieldExtend (k := 29) h30 ⟨[(.O,2),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p29
  have e30 := coreNoEThreeExtend (k := 29) h30 (by intro hm; cases hm) e29
  have h31 : MacroAt (n+31) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,2*c+23)::[]⟩ := .next h30 (by core_step)
  have p31 := coreShieldExtend (k := 30) h31 ⟨[(.O,0),(.W,0),(.O,0),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p30
  have e31 := coreNoEThreeExtend (k := 30) h31 (by intro hm; cases hm) e30
  have h32 : MacroAt (n+32) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.W,2*c+23)::[]⟩ := .next h31 (by core_step)
  have p32 := coreShieldExtend (k := 31) h32 ⟨[(.O,0),(.W,0),(.O,0),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p31
  have e32 := coreNoEThreeExtend (k := 31) h32 (by intro hm; cases hm) e31
  have h33 : MacroAt (n+33) ⟨.mBR,(.O,3)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,2*c+23)::[]⟩ := .next h32 (by core_step)
  have p33 := coreShieldExtend (k := 32) h33 ⟨[(.O,3),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p32
  have e33 := coreNoEThreeExtend (k := 32) h33 (by intro hm; cases hm) e32
  have h34 : MacroAt (n+34) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+23)::[]⟩ := .next h33 (by core_step)
  have p34 := coreShieldExtend (k := 33) h34 ⟨[(.O,0),(.W,0),(.O,1),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p33
  have e34 := coreNoEThreeExtend (k := 33) h34 (by intro hm; cases hm) e33
  have h35 : MacroAt (n+35) ⟨.mAR,(.O,0)::(.W,2*c+24)::(.O,1)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,[]⟩ := .next h34 (by core_step)
  have p35 := coreShieldExtend (k := 34) h35 ⟨[(.O,0),(.W,2*c+24),(.O,1),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p34
  have e35 := coreNoEThreeExtend (k := 34) h35 (by intro hm; cases hm) e34
  have h36 : MacroAt (n+36) ⟨.mBR,(.O,1)::(.W,2*c+24)::(.O,1)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,[]⟩ := .next h35 (by core_step)
  have p36 := coreShieldExtend (k := 35) h36 ⟨[(.O,1),(.W,2*c+24),(.O,1),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p35
  have e36 := coreNoEThreeExtend (k := 35) h36 (by intro hm; cases hm) e35
  have h37 : MacroAt (n+37) ⟨.mCL,(.O,1)::(.W,2*c+24)::(.O,1)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::[]⟩ := .next h36 (by core_step)
  have p37 := coreShieldExtend (k := 36) h37 ⟨[(.O,1),(.W,2*c+24),(.O,1),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p36
  have e37 := coreNoEThreeExtend (k := 36) h37 (by intro hm; cases hm) e36
  have h38 : MacroAt (n+38) ⟨.mEL,(.W,2*c+24)::(.O,1)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,0)::[]⟩ := .next h37 (by core_step)
  have p38 := coreShieldExtend (k := 37) h38 ⟨[(.W,2*c+24),(.O,1),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p37
  have e38 := coreNoEThreeExtend (k := 37) h38 (by rintro _ ⟨_,he⟩; cases he) e37
  have h39 : MacroAt (n+39) ⟨.mEL,(.O,1)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+25)::[]⟩ := .next h38 (by core_step)
  have p39 := coreShieldExtend (k := 38) h39 ⟨[(.O,1),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p38
  have e39 := coreNoEThreeExtend (k := 38) h39 (by rintro _ ⟨_,he⟩; cases he) e38
  have h40 : MacroAt (n+40) ⟨.mAR,(.O,0)::(.Z,0)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+25)::[]⟩ := .next h39 (by core_step)
  have p40 := coreShieldExtend (k := 39) h40 ⟨[(.O,0),(.Z,0),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p39
  have e40 := coreNoEThreeExtend (k := 39) h40 (by intro hm; cases hm) e39
  have h41 : MacroAt (n+41) ⟨.mAR,(.O,0)::(.W,2*c+25)::(.Z,0)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,[]⟩ := .next h40 (by core_step)
  have p41 := coreShieldExtend (k := 40) h41 ⟨[(.O,0),(.W,2*c+25),(.Z,0),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p40
  have e41 := coreNoEThreeExtend (k := 40) h41 (by intro hm; cases hm) e40
  have h42 : MacroAt (n+42) ⟨.mBR,(.O,1)::(.W,2*c+25)::(.Z,0)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,[]⟩ := .next h41 (by core_step)
  have p42 := coreShieldExtend (k := 41) h42 ⟨[(.O,1),(.W,2*c+25),(.Z,0),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p41
  have e42 := coreNoEThreeExtend (k := 41) h42 (by intro hm; cases hm) e41
  have h43 : MacroAt (n+43) ⟨.mCL,(.O,1)::(.W,2*c+25)::(.Z,0)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::[]⟩ := .next h42 (by core_step)
  have p43 := coreShieldExtend (k := 42) h43 ⟨[(.O,1),(.W,2*c+25),(.Z,0),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p42
  have e43 := coreNoEThreeExtend (k := 42) h43 (by intro hm; cases hm) e42
  have h44 : MacroAt (n+44) ⟨.mEL,(.W,2*c+25)::(.Z,0)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,0)::[]⟩ := .next h43 (by core_step)
  have p44 := coreShieldExtend (k := 43) h44 ⟨[(.W,2*c+25),(.Z,0),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p43
  have e44 := coreNoEThreeExtend (k := 43) h44 (by rintro _ ⟨_,he⟩; cases he) e43
  have h45 : MacroAt (n+45) ⟨.mEL,(.Z,0)::(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+26)::[]⟩ := .next h44 (by core_step)
  have p45 := coreShieldExtend (k := 44) h45 ⟨[(.Z,0),(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p44
  have e45 := coreNoEThreeExtend (k := 44) h45 (by rintro _ ⟨_,he⟩; cases he) e44
  have h46 : MacroAt (n+46) ⟨.mCL,(.W,3)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,2*c+26)::[]⟩ := .next h45 (by core_step)
  have p46 := coreShieldExtend (k := 45) h46 ⟨[(.W,3),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p45
  have e46 := coreNoEThreeExtend (k := 45) h46 (by intro hm; cases hm) e45
  have h47 : MacroAt (n+47) ⟨.mAR,(.O,2)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,2*c+26)::[]⟩ := .next h46 (by core_step)
  have p47 := coreShieldExtend (k := 46) h47 ⟨[(.O,2),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p46
  have e47 := coreNoEThreeExtend (k := 46) h47 (by intro hm; cases hm) e46
  have h48 : MacroAt (n+48) ⟨.mFL,(.O,2)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.W,2*c+26)::[]⟩ := .next h47 (by core_step)
  have p48 := coreShieldExtend (k := 47) h48 ⟨[(.O,2),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p47
  have e48 := coreNoEThreeExtend (k := 47) h48 (by intro hm; cases hm) e47
  have h49 : MacroAt (n+49) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*c+26)::[]⟩ := .next h48 (by core_step)
  have p49 := coreShieldExtend (k := 48) h49 ⟨[(.O,2),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p48
  have e49 := coreNoEThreeExtend (k := 48) h49 (by intro hm; cases hm) e48
  have h50 : MacroAt (n+50) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,2*c+26)::[]⟩ := .next h49 (by core_step)
  have p50 := coreShieldExtend (k := 49) h50 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p49
  have e50 := coreNoEThreeExtend (k := 49) h50 (by intro hm; cases hm) e49
  have h51 : MacroAt (n+51) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,1)::(.W,2*c+26)::[]⟩ := .next h50 (by core_step)
  have p51 := coreShieldExtend (k := 50) h51 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p50
  have e51 := coreNoEThreeExtend (k := 50) h51 (by intro hm; cases hm) e50
  have h52 : MacroAt (n+52) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,1)::(.W,2*c+26)::[]⟩ := .next h51 (by core_step)
  have p52 := coreShieldExtend (k := 51) h52 ⟨[(.O,3),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p51
  have e52 := coreNoEThreeExtend (k := 51) h52 (by intro hm; cases hm) e51
  have h53 : MacroAt (n+53) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+26)::[]⟩ := .next h52 (by core_step)
  have p53 := coreShieldExtend (k := 52) h53 ⟨[(.O,1),(.W,0),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p52
  have e53 := coreNoEThreeExtend (k := 52) h53 (by intro hm; cases hm) e52
  exact ⟨h53,p53,e53⟩

#print axioms aTwoSmallFinish

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem aTwoLeave {n : Nat} (p b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*c+26)::R⟩) :
    MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*b+1)::(.O,1)::(.W,2*c+25)::R⟩ ∧ CoreShield T n 4 ∧ CoreNoEThree n 4 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*b),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,2)::(.W,2*c+25)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*b),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*b)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,0)::(.O,1)::(.W,2*c+25)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*b),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*b+1)::(.O,1)::(.W,2*c+25)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*b+1)::(.O,1)::(.W,2*c+25)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  exact ⟨h4,p4,e4⟩

#print axioms aTwoLeave

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem aOneEnter {n : Nat} (p b : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,2*b+1)::[]⟩) :
    MacroAt (n+20) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::[]⟩ ∧ CoreShield T n 20 ∧ CoreNoEThree n 20 := by
  have p0 := coreShieldRoot h ⟨[(.O,0),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.W,2*b+1),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mBR,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,1),(.W,2*b+1),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mCL,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,1),(.W,2*b+1),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mEL,(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,0)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,2*b+1),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by rintro _ ⟨_,he⟩; cases he) e3
  have h5 : MacroAt (n+5) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,2*b+2)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by rintro _ ⟨_,he⟩; cases he) e4
  have h6 : MacroAt (n+6) ⟨.mCL,(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.W,2*b+2)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.W,2*b+2)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.Z,0)::(.W,2*b+2)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mBR,(.O,4)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+2)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,4),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,0)::(.W,2*b+2)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,0),(.W,0),(.O,2),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.Z,1)::(.W,2*b+2)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,0),(.W,0),(.O,2),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mBR,(.O,5)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,1)::(.W,2*b+2)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,5),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,2*b+2)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.O,1),(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by intro hm; cases hm) e12
  have h14 : MacroAt (n+14) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.O,2)::(.W,2*b+1)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,1),(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by intro hm; cases hm) e13
  have h15 : MacroAt (n+15) ⟨.mEL,(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,0)::(.O,1)::(.W,2*b+1)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.W,0),(.O,3),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by rintro _ ⟨_,he⟩; cases he) e14
  have h16 : MacroAt (n+16) ⟨.mEL,(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,(.W,1)::(.O,1)::(.W,2*b+1)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,3),(.W,0),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by rintro _ ⟨_,he⟩; cases he) e15
  have h17 : MacroAt (n+17) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p+3)::T,(.W,1)::(.O,1)::(.W,2*b+1)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mAR,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+3)::T,(.O,1)::(.W,2*b+1)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,0),(.W,3),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+3)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,0),(.W,3),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.W,2*p+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::[]⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,2),(.W,2),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  exact ⟨h20,p20,e20⟩

#print axioms aOneEnter

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem aOneLeave {n : Nat} (p b : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.W,2*p+3)::T,(.W,2*b+6)::[]⟩) :
    MacroAt (n+35) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*b+7)::[]⟩ ∧ CoreShield T n 35 ∧ CoreNoEThree n 35 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,1),(.Z,0),(.W,2*p+3)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,1)::(.Z,0)::(.W,2*p+3)::T,(.O,2)::(.W,2*b+5)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,1),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,1)::(.Z,0)::(.W,2*p+3)::T,(.W,0)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,1),(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*p+3)::T,(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,2*p+3)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,2*p+3)::T,(.O,0)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,2*p+3)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*p+2)::T,(.O,0)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.W,2*p+2)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*p+2)::T,(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,2*p+2)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*p+1)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*p+1)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+1)::T,(.Z,1)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*p+1)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*p+1)::T,(.O,0)::(.Z,1)::(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,3),(.W,2*p+1)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*p+1)::T,(.W,2)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*p+1)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*p+1)::T,(.O,2)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*p+1)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*p+1)::T,(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,1),(.W,2*p+1)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*p+1)::T,(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,1),(.W,2*p+1)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*p+1)::T,(.W,1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p+1)::T,(.O,1)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,3),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,1)::(.O,1)::(.W,2*b+5)::[]⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,1)::(.W,2*b+5)::[]⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.O,0)::(.W,2*b+5)::[]⟩ := .next h23 (by core_step)
  have p24 := coreShieldExtend (k := 23) h24 ⟨[(.O,0),(.W,2),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p23
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  have h25 : MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+5)::[]⟩ := .next h24 (by core_step)
  have p25 := coreShieldExtend (k := 24) h25 ⟨[(.O,2),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p24
  have e25 := coreNoEThreeExtend (k := 24) h25 (by intro hm; cases hm) e24
  have h26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.W,2*b+5)::[]⟩ := .next h25 (by core_step)
  have p26 := coreShieldExtend (k := 25) h26 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p25
  have e26 := coreNoEThreeExtend (k := 25) h26 (by intro hm; cases hm) e25
  have h27 : MacroAt (n+27) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.Z,0)::(.W,2*b+5)::[]⟩ := .next h26 (by core_step)
  have p27 := coreShieldExtend (k := 26) h27 ⟨[(.O,0),(.W,0),(.O,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p26
  have e27 := coreNoEThreeExtend (k := 26) h27 (by intro hm; cases hm) e26
  have h28 : MacroAt (n+28) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::(.Z,0)::(.W,2*b+5)::[]⟩ := .next h27 (by core_step)
  have p28 := coreShieldExtend (k := 27) h28 ⟨[(.O,3),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p27
  have e28 := coreNoEThreeExtend (k := 27) h28 (by intro hm; cases hm) e27
  have h29 : MacroAt (n+29) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*b+5)::[]⟩ := .next h28 (by core_step)
  have p29 := coreShieldExtend (k := 28) h29 ⟨[(.O,0),(.W,0),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p28
  have e29 := coreNoEThreeExtend (k := 28) h29 (by intro hm; cases hm) e28
  have h30 : MacroAt (n+30) ⟨.mAR,(.O,0)::(.W,2*b+6)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,[]⟩ := .next h29 (by core_step)
  have p30 := coreShieldExtend (k := 29) h30 ⟨[(.O,0),(.W,2*b+6),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p29
  have e30 := coreNoEThreeExtend (k := 29) h30 (by intro hm; cases hm) e29
  have h31 : MacroAt (n+31) ⟨.mBR,(.O,1)::(.W,2*b+6)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,[]⟩ := .next h30 (by core_step)
  have p31 := coreShieldExtend (k := 30) h31 ⟨[(.O,1),(.W,2*b+6),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p30
  have e31 := coreNoEThreeExtend (k := 30) h31 (by intro hm; cases hm) e30
  have h32 : MacroAt (n+32) ⟨.mCL,(.O,1)::(.W,2*b+6)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.O,0)::[]⟩ := .next h31 (by core_step)
  have p32 := coreShieldExtend (k := 31) h32 ⟨[(.O,1),(.W,2*b+6),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p31
  have e32 := coreNoEThreeExtend (k := 31) h32 (by intro hm; cases hm) e31
  have h33 : MacroAt (n+33) ⟨.mEL,(.W,2*b+6)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,0)::[]⟩ := .next h32 (by core_step)
  have p33 := coreShieldExtend (k := 32) h33 ⟨[(.W,2*b+6),(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p32
  have e33 := coreNoEThreeExtend (k := 32) h33 (by rintro _ ⟨_,he⟩; cases he) e32
  have h34 : MacroAt (n+34) ⟨.mEL,(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*b+7)::[]⟩ := .next h33 (by core_step)
  have p34 := coreShieldExtend (k := 33) h34 ⟨[(.O,1),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p33
  have e34 := coreNoEThreeExtend (k := 33) h34 (by rintro _ ⟨_,he⟩; cases he) e33
  have h35 : MacroAt (n+35) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,(.W,2*b+7)::[]⟩ := .next h34 (by core_step)
  have p35 := coreShieldExtend (k := 34) h35 ⟨[(.O,0),(.Z,0),(.W,1),(.O,1),(.W,0),(.Z,0),(.W,2*p+1)],by simp,rfl⟩ p34
  have e35 := coreNoEThreeExtend (k := 34) h35 (by intro hm; cases hm) e34
  exact ⟨h35,p35,e35⟩

#print axioms aOneLeave

/-- One complete A phase with a single packed right word. -/
theorem aOneLoopOnce {n : Nat} (p b : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,
      [(.W,2*b+1)]⟩) :
    MacroAt (n+108) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,
      [(.W,2*b+7)]⟩ ∧ CoreNoEThree n 108 := by
  obtain ⟨h0,_,e0⟩ := aOneEnter p b T h
  obtain ⟨h1,_,e1⟩ := (CorePlan.last b).runWithNoEThree 0 _ ((.Z,0)::(.W,2*p+3)::T) h0
  obtain ⟨h2,_,e2⟩ := aOneLeave p b T h1
  have E := coreNoEThreeJoin (coreNoEThreeJoin e0 e1) (by simpa [Nat.add_assoc] using e2)
  exact ⟨by simpa [Nat.add_assoc] using h2,E⟩

#print axioms aOneLoopOnce

/-- One complete A phase with two right words. The entry and exit
width offsets encode actual even widths and retain their legal minima.
The three compressed cores contain 53, 269, and 53 steps. -/
theorem aTwoLoopOnce {n : Nat} (p b c : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T,
      [(.W,2*b+7),(.O,1),(.W,2*c+1)]⟩) :
    MacroAt (n+432) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,
      [(.W,2*b+1),(.O,1),(.W,2*c+25)]⟩ ∧ CoreNoEThree n 432 := by
  obtain ⟨h0,_,e0⟩ := aTwoEnter p b c T [] h
  obtain ⟨h1,_,e1⟩ := (CorePlan.last c).runWithNoEThree (2*b+4) _
    ((.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+3)::T) h0
  obtain ⟨h2,_,e2⟩ := aTwoTurn p b c T [] h1
  have P : CorePlan (2*b+5) [(.O,1),(.W,2*c+5)] (2*b+2) [(.O,1),(.W,2*c+21)] 269 := by
    have H := CorePlan.more b (CorePlan.last (c+2)) (CorePlan.last (c+4))
      (CorePlan.last (c+6)) (CorePlan.last (c+8))
    simpa [Nat.mul_add,Nat.add_assoc] using H
  obtain ⟨h3,_,e3⟩ := P.runWithNoEThree 0 _ ((.Z,0)::(.W,2*p+3)::T) h2
  obtain ⟨h4,_,e4⟩ := aTwoShift p b c T [] h3
  have h5e5 : MacroAt (((n+3)+53+18+269+32)+53)
      ⟨.mBR,(.O,1)::(.W,2*b)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,
        [(.W,2*c+26)]⟩ ∧ CoreNoEThree ((n+3)+53+18+269+32) 53 := by
    cases b with
    | zero =>
      obtain ⟨ha,_,ea⟩ := aTwoSmallFinish p c T h4
      exact ⟨ha,ea⟩
    | succ b =>
      have h4' : MacroAt ((n+3)+53+18+269+32)
          ⟨.mBR,(.O,2)::(.W,(2*b+1)+2)::(.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,
            [(.O,0),(.Z,0),(.O,0),(.W,2*(c+10)+1)]⟩ := by
        simpa [Nat.mul_add,Nat.add_assoc] using h4
      obtain ⟨ha,_,ea⟩ := (CorePlan.last (c+10)).runWithNoEThree (2*b+1) _
        ((.O,1)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T) h4'
      exact ⟨by simpa [Nat.mul_add,Nat.add_assoc] using ha,ea⟩
  obtain ⟨h5,e5⟩ := h5e5
  obtain ⟨h6,_,e6⟩ := aTwoLeave p b c T [] h5
  have E1 := coreNoEThreeJoin e0 e1
  have E2 := coreNoEThreeJoin E1 (by simpa [Nat.add_assoc] using e2)
  have E3 := coreNoEThreeJoin E2 (by simpa [Nat.add_assoc] using e3)
  have E4 := coreNoEThreeJoin E3 (by simpa [Nat.add_assoc] using e4)
  have E5 := coreNoEThreeJoin E4 (by simpa [Nat.add_assoc] using e5)
  have E6 := coreNoEThreeJoin E5 (by simpa [Nat.add_assoc] using e6)
  exact ⟨by simpa [Nat.add_assoc] using h6,E6⟩

#print axioms aTwoLoopOnce

/-- Batch a one-word phase down to its chosen positive even left width. -/
theorem aOneRepeat {n : Nat} (j p b : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2*j+1)::T,
      [(.W,2*b+1)]⟩) :
    MacroAt (n+108*j) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,
      [(.W,2*b+6*j+1)]⟩ ∧ CoreNoEThree n (108*j) := by
  induction j generalizing n b with
  | zero =>
    exact ⟨by simpa using h,by simpa using coreNoEThreeRoot h (by intro hm; cases hm)⟩
  | succ j ih =>
    have h' : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*(p+j)+3)::T,
        [(.W,2*b+1)]⟩ := by
      rw [show 2*(p+j)+3=2*p+2*(j+1)+1 by omega]
      exact h
    obtain ⟨h0,e0⟩ := aOneLoopOnce (p+j) b T h'
    have h0' : MacroAt (n+108) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2*j+1)::T,
        [(.W,2*(b+3)+1)]⟩ := by
      rw [show 2*p+2*j+1=2*(p+j)+1 by omega,
        show 2*(b+3)+1=2*b+7 by omega]
      exact h0
    obtain ⟨h1,e1⟩ := ih (b+3) h0'
    constructor
    · rw [show n+108*(j+1)=n+108+108*j by omega,
        show 2*b+6*(j+1)+1=2*(b+3)+6*j+1 by omega]
      exact h1
    · have E := coreNoEThreeJoin e0 e1
      rw [show 108*(j+1)=108+108*j by omega]
      exact E

/-- Batch an arbitrary number of two-word phases. Six units of the
first right word fund each period; its terminal right word gains 24. -/
theorem aTwoRepeat {n : Nat} (j p b c : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2*j+1)::T,
      [(.W,2*b+6*j+1),(.O,1),(.W,2*c+1)]⟩) :
    MacroAt (n+432*j) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+1)::T,
      [(.W,2*b+1),(.O,1),(.W,2*c+24*j+1)]⟩ ∧ CoreNoEThree n (432*j) := by
  induction j generalizing n c with
  | zero =>
    exact ⟨by simpa using h,by simpa using coreNoEThreeRoot h (by intro hm; cases hm)⟩
  | succ j ih =>
    have h' : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*(p+j)+3)::T,
        [(.W,2*(b+3*j)+7),(.O,1),(.W,2*c+1)]⟩ := by
      rw [show 2*(p+j)+3=2*p+2*(j+1)+1 by omega,
        show 2*(b+3*j)+7=2*b+6*(j+1)+1 by omega]
      exact h
    obtain ⟨h0,e0⟩ := aTwoLoopOnce (p+j) (b+3*j) c T h'
    have h0' : MacroAt (n+432) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*p+2*j+1)::T,
        [(.W,2*b+6*j+1),(.O,1),(.W,2*(c+12)+1)]⟩ := by
      rw [show 2*p+2*j+1=2*(p+j)+1 by omega,
        show 2*b+6*j+1=2*(b+3*j)+1 by omega,
        show 2*(c+12)+1=2*c+25 by omega]
      exact h0
    obtain ⟨h1,e1⟩ := ih (c+12) h0'
    constructor
    · rw [show n+432*(j+1)=n+432+432*j by omega,
        show 2*c+24*(j+1)+1=2*(c+12)+24*j+1 by omega]
      exact h1
    · have E := coreNoEThreeJoin e0 e1
      rw [show 432*(j+1)=432+432*j by omega]
      exact E

#print axioms aOneRepeat
#print axioms aTwoRepeat
