set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem cTwoOlderSeed {n : Nat} (v a k : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mCL,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v+3)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.O,0)::[]⟩) :
    MacroAt (n+20) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*k+2)::T,(.W,2*v+5)::(.O,1)::(.W,2*a+1)::[]⟩ ∧ CoreShield T n 20 ∧ CoreNoEThree n 20 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*a+1),(.Z,0),(.W,0),(.Z,0),(.W,2*v+3),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mEL,(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v+3)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.W,0)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.W,2*a+1),(.Z,0),(.W,0),(.Z,0),(.W,2*v+3),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by rintro _ ⟨_,he⟩; cases he) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v+3)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.W,2*a+2)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.Z,0),(.W,0),(.Z,0),(.W,2*v+3),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*v+3)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.O,0)::(.W,2*a+2)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.W,0),(.Z,0),(.W,2*v+3),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*v+3)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.O,0)::(.W,2*a+2)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,2),(.Z,0),(.W,2*v+3),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*v+3)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.Z,0)::(.W,2*a+2)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.Z,0),(.W,2*v+3),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mBR,(.O,0)::(.W,2*v+3)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+2)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,2*v+3),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*v+3)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.O,0)::(.Z,0)::(.W,2*a+2)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,0),(.Z,0),(.O,0),(.W,2*v+3),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*v+3)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.Z,1)::(.W,2*a+2)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.Z,0),(.O,0),(.W,2*v+3),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mBR,(.O,1)::(.W,2*v+3)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.O,0)::(.Z,1)::(.W,2*a+2)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,1),(.W,2*v+3),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,1)::(.W,2*v+4)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.W,2*a+2)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,1),(.W,2*v+4),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mCL,(.O,1)::(.W,2*v+4)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.O,2)::(.W,2*a+1)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,2*v+4),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mEL,(.W,2*v+4)::(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.W,0)::(.O,1)::(.W,2*a+1)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.W,2*v+4),(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by rintro _ ⟨_,he⟩; cases he) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::T,(.W,2*v+5)::(.O,1)::(.W,2*a+1)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.O,0),(.W,0),(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.Z,1)::(.W,2*k+3)::T,(.W,0)::(.Z,0)::(.W,2*v+5)::(.O,1)::(.W,2*a+1)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.Z,1),(.W,2*k+3)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,2*k+3)::T,(.O,0)::(.W,0)::(.Z,0)::(.W,2*v+5)::(.O,1)::(.W,2*a+1)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,0),(.W,2*k+3)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mFL,(.O,0)::(.W,2*k+3)::T,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v+5)::(.O,1)::(.W,2*a+1)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,2*k+3)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mBR,(.O,2)::(.W,2*k+2)::T,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v+5)::(.O,1)::(.W,2*a+1)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,2),(.W,2*k+2)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*k+2)::T,(.W,0)::(.Z,0)::(.W,2*v+5)::(.O,1)::(.W,2*a+1)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*k+2)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mBR,(.W,1)::(.O,0)::(.W,2*k+2)::T,(.O,0)::(.Z,0)::(.W,2*v+5)::(.O,1)::(.W,2*a+1)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.W,1),(.O,0),(.W,2*k+2)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*k+2)::T,(.W,2*v+5)::(.O,1)::(.W,2*a+1)::[]⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.Z,0),(.W,1),(.O,0),(.W,2*k+2)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  exact ⟨h20,p20,e20⟩

#print axioms cTwoOlderSeed

/-- A common earlier C boundary for the two-word donor family.
The first right run is constructed by copying the buried even left
word and adding two. The blank-run cause of that buried word is not
assumed or established by this theorem. -/
theorem cOlderTwoPacketThroughRecovery {n : Nat} (v a k b : Nat)
    (L : List (TokL × Nat))
    (h : MacroAt n ⟨.mCL,
      (.O,1)::(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v+3)::
        (.O,0)::(.W,0)::(.Z,1)::(.W,2*k+3)::(.Z,1)::(.W,b)::L,[(.O,0)]⟩) :
    MacroAt (n+90) ⟨.mEL,(.O,2)::(.W,2*k+2)::(.Z,1)::(.W,b)::L,
      [(.W,1),(.O,1),(.W,2*v+3),(.O,1),(.W,2*a+5)]⟩ ∧
    MacroAt (n+222) ⟨.mAR,(.O,0)::(.W,2*k+3)::(.Z,1)::(.W,b)::L,
      [(.O,0),(.Z,0),(.W,2*v+2),(.O,1),(.W,2*a+13)]⟩ ∧
    ClockQuiet ((.W,2*k+2)::(.Z,1)::(.W,b)::L) (n+90) 132 := by
  obtain ⟨h0,_,_⟩ := cTwoOlderSeed v a k ((.Z,1)::(.W,b)::L) h
  obtain ⟨h1,h2,q2⟩ := aEvenPacketThroughRecovery v a (2*k+2) b L h0
  exact ⟨by simpa [Nat.add_assoc] using h1,by simpa [Nat.add_assoc] using h2,by simpa [Nat.add_assoc] using q2⟩

#print axioms cOlderTwoPacketThroughRecovery
