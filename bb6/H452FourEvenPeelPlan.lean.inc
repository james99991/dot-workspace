set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bPeelShortToTall {n : Nat} (p q s a : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+2)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+1)::T,(.W,2*a+2)::R⟩) :
    MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*p+2)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::R⟩ ∧ CoreShield T n 13 ∧ CoreNoEThree n 13 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*p+2),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+1)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+2)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+1)::T,(.O,2)::(.W,2*a+1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*p+2),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+1)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+2)::(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+1)::T,(.W,0)::(.O,1)::(.W,2*a+1)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*p+2),(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+1)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+1)::T,(.W,2*p+3)::(.O,1)::(.W,2*a+1)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,0),(.W,2*q+2),(.Z,1),(.W,2*s+1)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*s+1)::T,(.W,2*q+2)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+1)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.Z,1),(.W,2*s+1)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by rintro _ ⟨_,he⟩; cases he) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*s+1)::T,(.O,0)::(.W,2*q+2)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+1)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,2*s+1)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*s+1)::T,(.Z,0)::(.W,2*q+2)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+1)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,2*s+1)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*s)::T,(.O,0)::(.Z,0)::(.W,2*q+2)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+1)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*s)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*s)::T,(.W,2*q+2)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+1)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*s)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mBR,(.W,2*q+3)::(.O,0)::(.W,2*s)::T,(.O,0)::(.Z,0)::(.W,2*p+3)::(.O,1)::(.W,2*a+1)::R⟩ := .next h8 (by simp [stepMacro,pushOL,pushWL,pushZ1L,pushZL,pushOR,pushZ1R,pushWR,push01PairsR,tailOL,tailWL,tailZL,tailOR,tailZR,tailWR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc]; rw [show 2*(q+1)=(2*q+1)+1 by omega]; simp; omega)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.W,2*q+3),(.O,0),(.W,2*s)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s)::T,(.W,2*p+3)::(.O,1)::(.W,2*a+1)::R⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,0),(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s)::T,(.O,1)::(.W,2*a+1)::R⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,0),(.W,2*p+3),(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*p+3)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s)::T,(.Z,0)::(.O,0)::(.W,2*a+1)::R⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,0),(.W,2*p+3),(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*p+2)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::R⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.O,2),(.W,2*p+2),(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by intro hm; cases hm) e12
  exact ⟨h13,p13,e13⟩

#print axioms bPeelShortToTall

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bPeelTallToShort {n : Nat} (p q s a : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+1)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s)::T,(.W,2*a+2)::R⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::(.W,2*a+1)::R⟩ ∧ CoreShield T n 18 ∧ CoreNoEThree n 18 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*p+1),(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+1)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s)::T,(.O,2)::(.W,2*a+1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*p+1),(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+1)::(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s)::T,(.W,0)::(.O,1)::(.W,2*a+1)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*p+1),(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s)::T,(.W,2*p+2)::(.O,1)::(.W,2*a+1)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,2*q+3),(.O,0),(.W,2*s)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,2*q+3)::(.O,0)::(.W,2*s)::T,(.O,0)::(.W,2*p+2)::(.O,1)::(.W,2*a+1)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,2*q+3),(.O,0),(.W,2*s)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*q+2)::(.O,0)::(.W,2*s)::T,(.O,0)::(.W,2*p+2)::(.O,1)::(.W,2*a+1)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.W,2*q+2),(.O,0),(.W,2*s)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*q+2)::(.O,0)::(.W,2*s)::T,(.Z,0)::(.W,2*p+2)::(.O,1)::(.W,2*a+1)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,2*q+2),(.O,0),(.W,2*s)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*p+2)::(.O,1)::(.W,2*a+1)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.O,0)::(.Z,0)::(.W,2*p+2)::(.O,1)::(.W,2*a+1)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.Z,1)::(.W,2*p+2)::(.O,1)::(.W,2*a+1)::R⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.O,0)::(.Z,1)::(.W,2*p+2)::(.O,1)::(.W,2*a+1)::R⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,3),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.W,2*p+2)::(.O,1)::(.W,2*a+1)::R⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.O,2)::(.W,2*p+1)::(.O,1)::(.W,2*a+1)::R⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.W,0)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,2*a+1)::R⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,1),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.W,1)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,2*a+1)::R⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,1),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.W,1)::(.O,1)::(.W,2*p+1)::(.O,1)::(.W,2*a+1)::R⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.Z,0),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.O,1)::(.W,2*p+1)::(.O,1)::(.W,2*a+1)::R⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::(.W,2*a+1)::R⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::(.O,1)::(.W,2*a+1)::R⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,0),(.Z,0),(.W,2*q+1),(.O,0),(.W,2*s)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  exact ⟨h18,p18,e18⟩

#print axioms bPeelTallToShort

/-- One complete peel of a buried even left word. The old right
list pays a charge of six; the moved word becomes a new first
right word. The untouched tail still contains the next left pair. -/
theorem bPeelOne {n : Nat} (p q s c : Nat) (R : List Nat) (T : List (TokL × Nat))
    (hB : ClockBudget 6 (c::R))
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::
      (.Z,1)::(.W,2*s+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,c)::corePack R⟩) :
    ∃ d U, clockSweep 6 (c::R)=d::U ∧
      MacroAt (n+(shortCount R.length+coreCount R.length+31))
        ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*q+1)::(.O,0)::(.W,2*s)::T,
          (.O,0)::(.Z,0)::(.O,0)::(.W,2*p+1)::corePack (d::U)⟩ ∧
      CoreNoEThree n (shortCount R.length+coreCount R.length+31) := by
  obtain ⟨d,S,hs,P⟩ := shortCorePlanOfBudget c R (clockBudgetMono (by decide : 2≤6) _ hB)
  have h4 := clockBudgetSweep 2 4 (c::R) (by decide) hB
  rw [hs] at h4
  have hd : d%2=1 := by cases S <;> exact (show d%2=1 from by first | exact h4 | exact h4.1)
  obtain ⟨a,rfl⟩ : ∃ a, d=2*a+1 := ⟨d/2,by omega⟩
  have hS : S.length=R.length := by
    have H := clockSweep_length 2 (c::R); rw [hs] at H; simpa using H
  obtain ⟨e,U,hu,Q⟩ := corePlanOfBudget (2*a+1) S h4
  have h0 := clockBudgetSweep 4 0 ((2*a+1)::S) (by decide) h4
  rw [hu] at h0
  have he : e%2=1 := by cases U <;> exact (show e%2=1 from by first | exact h0 | exact h0.1)
  obtain ⟨b,rfl⟩ : ∃ b, e=2*b+1 := ⟨e/2,by omega⟩
  obtain ⟨h1,_,e1⟩ := P.run (2*p+1) _ ((.O,0)::(.W,2*q+2)::(.Z,1)::(.W,2*s+1)::T) h
  obtain ⟨h2,_,e2⟩ := bPeelShortToTall p q s a T (corePack S) h1
  obtain ⟨h3,_,e3⟩ := Q.runWithNoEThree (2*p) _ ((.Z,0)::(.W,2*q+3)::(.O,0)::(.W,2*s)::T) h2
  obtain ⟨h4',_,e4⟩ := bPeelTallToShort p q s b T (corePack U) h3
  have D1 := coreNoEThreeJoin e1 e2
  have D2 := coreNoEThreeJoin D1 (by simpa [Nat.add_assoc,hS] using e3)
  have D3 := coreNoEThreeJoin D2 (by simpa [Nat.add_assoc,hS] using e4)
  have count : shortCount R.length+13+coreCount R.length+18 =
      shortCount R.length+coreCount R.length+31 := by omega
  refine ⟨2*b+1,U,?_,?_,?_⟩
  · rw [show (6:Nat)=2+4 by decide,←clockSweep_add,hs,hu]
  · rw [←count]
    simpa [hS,corePack,Nat.add_assoc] using h4'
  · rw [←count]
    exact D3

#print axioms bPeelOne

/-- The suffix of the left packet that can still be transferred. Each
input width is 2*a+4, one larger than the carried odd word. -/
def peelLeft (tail : List (TokL × Nat)) : List Nat → List (TokL × Nat)
  | [] => tail
  | s::L => (.Z,1)::(.W,2*s+3)::peelLeft tail L

/-- Arithmetic transcript for transferring a finite set of left words.
The time records both core calls and the two small connectors per word. -/
inductive PeelPlan : Nat → Nat → List Nat → List Nat → Nat → Nat → List Nat → Nat → Prop
  | nil (p q c : Nat) (R : List Nat) : PeelPlan p q [] (c::R) p q (c::R) 0
  | cons {p q s c d f g : Nat} {xs R U V : List Nat} {k : Nat}
      (budget : ClockBudget 6 (c::R)) (sweep : clockSweep 6 (c::R)=d::U)
      (rest : PeelPlan q s xs ((2*p+1)::d::U) f g V k) :
      PeelPlan p q (s::xs) (c::R) f g V (shortCount R.length+coreCount R.length+31+k)

def peelFrame (p q : Nat) (L : List (TokL × Nat)) (R : List Nat) : Config :=
  ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+1)::(.O,0)::(.W,2*q+2)::L,
    (.O,0)::(.Z,0)::(.O,0)::(match R with | [] => [] | c::S => (.W,c)::corePack S)⟩

/-- A plan checks every alternating short/tall pair without inspecting
the unvisited tail; no E/O3 can occur in any transferred segment. -/
theorem PeelPlan.run {p q f g k : Nat} {xs I J : List Nat} (plan : PeelPlan p q xs I f g J k)
    (n : Nat) (tail : List (TokL × Nat))
    (h : MacroAt n (peelFrame p q (peelLeft tail xs) I)) :
    MacroAt (n+k) (peelFrame f g tail J) ∧ CoreNoEThree n k := by
  induction plan generalizing n with
  | nil p q c R =>
    have e := coreNoEThreeRoot h (by simp [peelFrame])
    exact ⟨by simpa [peelLeft] using h,e⟩
  | @cons p q s c d f g xs R U V k budget eq rest ih =>
    obtain ⟨z,S,hs,h1,q1⟩ := bPeelOne p q (s+1) c R (peelLeft tail xs) budget
      (by simpa [peelFrame,peelLeft,corePack,Nat.mul_add,Nat.add_assoc] using h)
    rw [eq] at hs
    obtain ⟨rfl,rfl⟩ := List.cons.inj hs
    have H : MacroAt (n+(shortCount R.length+coreCount R.length+31))
        (peelFrame q s (peelLeft tail xs) ((2*p+1)::d::U)) := by
      simpa [peelFrame,corePack,Nat.mul_add,Nat.add_assoc] using h1
    obtain ⟨h2,q2⟩ := ih _ H
    exact ⟨by simpa [Nat.add_assoc] using h2,coreNoEThreeJoin q1 q2⟩

#print axioms PeelPlan.run
