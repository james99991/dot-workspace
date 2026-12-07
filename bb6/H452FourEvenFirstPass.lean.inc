set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem dTwoPeelEnter {n : Nat} (v p q : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,1)::(.O,1)::(.W,2*v+3)::(.O,1)::(.W,9)::[]⟩) :
    MacroAt (n+11) ⟨.mBR,(.O,2)::(.W,2*v+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,9)::[]⟩ ∧ CoreShield T n 11 := by
  have p0 := coreShieldRoot h ⟨[(.O,2),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,1)::(.O,1)::(.W,2*v+3)::(.O,1)::(.W,9)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p0
  have h2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,1)::(.W,2*v+3)::(.O,1)::(.W,9)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.W,1),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p1
  have h3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.Z,0)::(.O,0)::(.W,2*v+3)::(.O,1)::(.W,9)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,0),(.W,1),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p2
  have h4 : MacroAt (n+4) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*v+3)::(.O,1)::(.W,9)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,2),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.W,2*v+3)::(.O,1)::(.W,9)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.Z,0)::(.W,2*v+3)::(.O,1)::(.W,9)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.Z,0)::(.W,2*v+3)::(.O,1)::(.W,9)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,3),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,2*v+3)::(.O,1)::(.W,9)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p7
  have h9 : MacroAt (n+9) ⟨.mAR,(.O,0)::(.W,2*v+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,1)::(.W,9)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,2*v+4),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p8
  have h10 : MacroAt (n+10) ⟨.mFL,(.O,0)::(.W,2*v+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.Z,0)::(.O,0)::(.W,9)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,0),(.W,2*v+4),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,2)::(.W,2*v+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,9)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,2),(.W,2*v+3),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p10
  exact ⟨h11,p11⟩

#print axioms dTwoPeelEnter

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem dTwoPeelTurn {n : Nat} (v p q : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*v+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,14)::[]⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*v+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,13)::[]⟩ ∧ CoreShield T n 7 ∧ CoreNoEThree n 7 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*v+2),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*v+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,2)::(.W,13)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*v+2),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*v+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,0)::(.O,1)::(.W,13)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*v+2),(.O,1),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,2*v+3)::(.O,1)::(.W,13)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,1),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,2*v+3)::(.O,1)::(.W,13)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*v+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,1)::(.W,13)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.W,2*v+3),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*v+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.Z,0)::(.O,0)::(.W,13)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,2*v+3),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*v+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,13)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*v+2),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  exact ⟨h7,p7,e7⟩

#print axioms dTwoPeelTurn

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem dTwoPeelStage {n : Nat} (v p q : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*v+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,18)::[]⟩) :
    MacroAt (n+24) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+3)::(.O,0)::(.W,2*q)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ ∧ CoreShield T n 24 ∧ CoreNoEThree n 24 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*v+1),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*v+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,2)::(.W,17)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*v+1),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*v+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,0)::(.O,1)::(.W,17)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*v+1),(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,2*v+2)::(.O,1)::(.W,17)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.W,2*v+2)::(.O,1)::(.W,17)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.W,0),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.W,2*v+2)::(.O,1)::(.W,17)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,2),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.Z,0)::(.W,2*v+2)::(.O,1)::(.W,17)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.Z,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,1)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*v+2)::(.O,1)::(.W,17)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,1),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,2*p+3)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.Z,0)::(.W,2*v+2)::(.O,1)::(.W,17)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,0),(.W,2*p+3),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,2*p+3)::(.Z,1)::(.W,2*q+1)::T,(.Z,1)::(.W,2*v+2)::(.O,1)::(.W,17)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,2*p+3),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,2)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,0)::(.Z,1)::(.W,2*v+2)::(.O,1)::(.W,17)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,2),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,2*v+2)::(.O,1)::(.W,17)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,1),(.W,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.O,2)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,0)::(.O,1)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.W,0),(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,(.W,1)::(.O,1)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,0),(.W,2*p+2),(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mEL,(.Z,1)::(.W,2*q+1)::T,(.W,2*p+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.Z,1),(.W,2*q+1)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by rintro _ ⟨_,he⟩; cases he) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,2*q+1)::T,(.O,0)::(.W,2*p+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,2*q+1)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,2*q+1)::T,(.Z,0)::(.W,2*p+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,2*q+1)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,2*q)::T,(.O,0)::(.Z,0)::(.W,2*p+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,2),(.W,2*q)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*q)::T,(.W,2*p+2)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*q)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mBR,(.W,2*p+3)::(.O,0)::(.W,2*q)::T,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h19 (by simp [stepMacro,pushOL,pushWL,pushZ1L,pushZL,pushOR,pushZ1R,pushWR,push01PairsR,tailOL,tailWL,tailZL,tailOR,tailZR,tailWR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc]; rw [show 2*(p+1)=(2*p+1)+1 by omega]; simp; omega)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.W,2*p+3),(.O,0),(.W,2*q)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*p+3)::(.O,0)::(.W,2*q)::T,(.W,1)::(.O,1)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,0),(.Z,0),(.W,2*p+3),(.O,0),(.W,2*q)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p+3)::(.O,0)::(.W,2*q)::T,(.O,1)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p+3),(.O,0),(.W,2*q)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*p+3)::(.O,0)::(.W,2*q)::T,(.Z,0)::(.O,0)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*p+3),(.O,0),(.W,2*q)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+3)::(.O,0)::(.W,2*q)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*v+1)::(.O,1)::(.W,17)::[]⟩ := .next h23 (by core_step)
  have p24 := coreShieldExtend (k := 23) h24 ⟨[(.O,2),(.W,0),(.Z,0),(.W,2*p+3),(.O,0),(.W,2*q)],by simp,rfl⟩ p23
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  exact ⟨h24,p24,e24⟩

#print axioms dTwoPeelStage

/-- The first transfer pass starts exactly 148 boundaries after any
D2-shaped donor with an even following left word. The large source
right word is carried in the same form that PeelPlan can consume. -/
theorem dTwoEntersPeel {n : Nat} (v p q : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T,
      [(.W,1),(.O,1),(.W,2*v+3),(.O,1),(.W,9)]⟩) :
    MacroAt (n+148) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*p+3)::(.O,0)::(.W,2*q)::T,
      [(.O,0),(.Z,0),(.O,0),(.W,2*v+1),(.O,1),(.W,17)]⟩ := by
  obtain ⟨h1,_⟩ := dTwoPeelEnter v p q T h
  obtain ⟨h2,_,_⟩ := (CorePlan.last 4).runWithNoEThree (2*v+1) _
    ((.O,1)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T) h1
  obtain ⟨h3,_,_⟩ := dTwoPeelTurn v p q T h2
  obtain ⟨h4,_,_⟩ := (CorePlan.last 6).runWithNoEThree (2*v) _
    ((.Z,0)::(.W,0)::(.Z,0)::(.O,0)::(.W,2*p+2)::(.Z,1)::(.W,2*q+1)::T) h3
  obtain ⟨h5,_,_⟩ := dTwoPeelStage v p q T h4
  simpa [Nat.add_assoc] using h5

#print axioms dTwoEntersPeel
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bRedistributeMore {n : Nat} (a b : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.W,a)::T,(.O,2)::(.W,2*b+1)::(.O,1)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.W,2*b+1)::(.Z,1)::(.W,a)::T,(.O,2)::R⟩ ∧ CoreShield T n 7 ∧ CoreNoEThree n 7 := by
  have p0 := coreShieldRoot h ⟨[(.W,a)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mFL,(.O,0)::(.Z,2)::(.W,a)::T,(.Z,0)::(.O,0)::(.W,2*b)::(.O,1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.Z,2),(.W,a)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mBR,(.O,0)::(.Z,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b)::(.O,1)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.Z,1),(.W,a)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::(.W,a)::T,(.O,0)::(.W,2*b)::(.O,1)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,0),(.Z,0),(.O,0),(.Z,1),(.W,a)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::(.W,a)::T,(.Z,0)::(.W,2*b)::(.O,1)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.Z,0),(.O,0),(.Z,1),(.W,a)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mBR,(.O,1)::(.Z,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b)::(.O,1)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,1),(.Z,1),(.W,a)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mAR,(.O,0)::(.W,0)::(.Z,1)::(.W,a)::T,(.W,2*b)::(.O,1)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,0),(.Z,1),(.W,a)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.W,2*b+1)::(.Z,1)::(.W,a)::T,(.O,2)::R⟩ := .next h6 (by simp [stepMacro,pushOL,pushWL,pushZ1L,pushZL,pushOR,pushZ1R,pushWR,push01PairsR,tailOL,tailWL,tailZL,tailOR,tailZR,tailWR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc]; cases b with | zero => rfl | succ b => rw [show 2*(b+1)=(2*b+1)+1 by omega]; simp; omega)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.W,2*b+1),(.Z,1),(.W,a)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  exact ⟨h7,p7,e7⟩

#print axioms bRedistributeMore

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bRedistributeLast {n : Nat} (a b : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.W,a)::T,(.O,2)::(.W,2*b+1)::[]⟩) :
    MacroAt (n+7) ⟨.mBR,(.W,2*b+1)::(.Z,1)::(.W,a)::T,(.O,0)::[]⟩ ∧ CoreShield T n 7 ∧ CoreNoEThree n 7 := by
  have p0 := coreShieldRoot h ⟨[(.W,a)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mFL,(.O,0)::(.Z,2)::(.W,a)::T,(.Z,0)::(.O,0)::(.W,2*b)::[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.Z,2),(.W,a)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mBR,(.O,0)::(.Z,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b)::[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.Z,1),(.W,a)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::(.W,a)::T,(.O,0)::(.W,2*b)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,0),(.Z,0),(.O,0),(.Z,1),(.W,a)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::(.W,a)::T,(.Z,0)::(.W,2*b)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.Z,0),(.O,0),(.Z,1),(.W,a)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mBR,(.O,1)::(.Z,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,1),(.Z,1),(.W,a)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mAR,(.O,0)::(.W,0)::(.Z,1)::(.W,a)::T,(.W,2*b)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.W,0),(.Z,1),(.W,a)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.W,2*b+1)::(.Z,1)::(.W,a)::T,(.O,0)::[]⟩ := .next h6 (by simp [stepMacro,pushOL,pushWL,pushZ1L,pushZL,pushOR,pushZ1R,pushWR,push01PairsR,tailOL,tailWL,tailZL,tailOR,tailZR,tailWR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc]; cases b with | zero => rfl | succ b => rw [show 2*(b+1)=(2*b+1)+1 by omega]; simp; omega)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.W,2*b+1),(.Z,1),(.W,a)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  exact ⟨h7,p7,e7⟩

#print axioms bRedistributeLast

def redistributeRight : Nat → List Nat → List (TokR × Nat)
  | b, [] => [(.W,2*b+1)]
  | b, c::xs => (.W,2*b+1)::(.O,1)::redistributeRight c xs

def redistributeLeft : Nat → List (TokL × Nat) → List Nat → List (TokL × Nat)
  | a, T, [] => (.W,a)::T
  | a, T, b::xs => redistributeLeft (2*b+1) ((.Z,1)::(.W,a)::T) xs

/-- All packed right words return to the left, last word first,
without changing their widths. Each transfer costs exactly seven
macro boundaries and avoids E/O3. -/
theorem bRedistributeAll {n : Nat} (a b : Nat) (xs : List Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.W,a)::T,(.O,2)::redistributeRight b xs⟩) :
    MacroAt (n+7*(xs.length+1))
      ⟨.mBR,redistributeLeft a T (b::xs),[(.O,0)]⟩ ∧
    CoreNoEThree n (7*(xs.length+1)) := by
  induction xs generalizing n a b T with
  | nil =>
    obtain ⟨h0,_,e0⟩ := bRedistributeLast a b T h
    exact ⟨by simpa [redistributeLeft] using h0,by simpa using e0⟩
  | cons c xs ih =>
    obtain ⟨h0,_,e0⟩ := bRedistributeMore a b T (redistributeRight c xs) h
    obtain ⟨h1,e1⟩ := ih (2*b+1) c ((.Z,1)::(.W,a)::T) h0
    have count : 7*((c::xs).length+1)=7+7*(xs.length+1) := by simp; omega
    rw [count]
    exact ⟨by simpa [Nat.add_assoc,redistributeLeft] using h1,coreNoEThreeJoin e0 e1⟩

#print axioms bRedistributeAll
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bEndBegin {n : Nat} (u b : Nat) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*u+4)::(.O,0)::(.W,0)::(.O,1)::[],(.W,2*b+2)::R⟩) :
    MacroAt (n+10) ⟨.mBR,(.O,2)::(.W,2*u+4)::(.Z,0)::(.W,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ ∧ CoreNoEThree n 10 := by

  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*u+4)::(.O,0)::(.W,0)::(.O,1)::[],(.O,2)::(.W,2*b+1)::R⟩ := .next h (by core_step)
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*u+4)::(.O,0)::(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*b+1)::R⟩ := .next h1 (by core_step)
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,0)::(.O,1)::[],(.W,2*u+5)::(.O,1)::(.W,2*b+1)::R⟩ := .next h2 (by core_step)
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mEL,(.O,1)::[],(.W,0)::(.Z,0)::(.W,2*u+5)::(.O,1)::(.W,2*b+1)::R⟩ := .next h3 (by core_step)
  have e4 := coreNoEThreeExtend (k := 3) h4 (by rintro _ ⟨_,he⟩; cases he) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::[],(.W,0)::(.Z,0)::(.W,2*u+5)::(.O,1)::(.W,2*b+1)::R⟩ := .next h4 (by core_step)
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mBR,(.W,0)::[],(.O,0)::(.Z,0)::(.W,2*u+5)::(.O,1)::(.W,2*b+1)::R⟩ := .next h5 (by core_step)
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::[],(.W,2*u+5)::(.O,1)::(.W,2*b+1)::R⟩ := .next h6 (by core_step)
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,2*u+5)::(.Z,0)::(.W,0)::[],(.O,1)::(.W,2*b+1)::R⟩ := .next h7 (by core_step)
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,2*u+5)::(.Z,0)::(.W,0)::[],(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h8 (by core_step)
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,2)::(.W,2*u+4)::(.Z,0)::(.W,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h9 (by core_step)
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  exact ⟨h10,e10⟩

#print axioms bEndBegin

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bEndSecond {n : Nat} (u b : Nat) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*u+3)::(.Z,0)::(.W,0)::[],(.W,2*b+2)::R⟩) :
    MacroAt (n+29) ⟨.mBR,(.O,2)::(.W,2*u+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ ∧ CoreNoEThree n 29 := by

  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*u+3)::(.Z,0)::(.W,0)::[],(.O,2)::(.W,2*b+1)::R⟩ := .next h (by core_step)
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*u+3)::(.Z,0)::(.W,0)::[],(.W,0)::(.O,1)::(.W,2*b+1)::R⟩ := .next h1 (by core_step)
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::[],(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h2 (by core_step)
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::[],(.O,0)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h3 (by core_step)
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::[],(.O,0)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h4 (by core_step)
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::[],(.Z,0)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h5 (by core_step)
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h6 (by core_step)
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h7 (by core_step)
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::[],(.Z,1)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h8 (by core_step)
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,1)::[],(.O,0)::(.Z,1)::(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h9 (by core_step)
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::[],(.W,2*u+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h10 (by core_step)
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::[],(.O,2)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h11 (by core_step)
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::[],(.W,0)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h12 (by core_step)
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,[],(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h13 (by core_step)
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mCL,[],(.O,0)::(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h14 (by core_step)
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::[],(.O,0)::(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h15 (by core_step)
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::[],(.Z,0)::(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h16 (by core_step)
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h17 (by core_step)
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h18 (by core_step)
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h19 (by core_step)
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h20 (by core_step)
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h21 (by core_step)
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h22 (by core_step)
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h23 (by core_step)
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  have h25 : MacroAt (n+25) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h24 (by core_step)
  have e25 := coreNoEThreeExtend (k := 24) h25 (by intro hm; cases hm) e24
  have h26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h25 (by core_step)
  have e26 := coreNoEThreeExtend (k := 25) h26 (by intro hm; cases hm) e25
  have h27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.W,2*u+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*b+1)::R⟩ := .next h26 (by core_step)
  have e27 := coreNoEThreeExtend (k := 26) h27 (by intro hm; cases hm) e26
  have h28 : MacroAt (n+28) ⟨.mFL,(.O,0)::(.W,2*u+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h27 (by core_step)
  have e28 := coreNoEThreeExtend (k := 27) h28 (by intro hm; cases hm) e27
  have h29 : MacroAt (n+29) ⟨.mBR,(.O,2)::(.W,2*u+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h28 (by core_step)
  have e29 := coreNoEThreeExtend (k := 28) h29 (by intro hm; cases hm) e28
  exact ⟨h29,e29⟩

#print axioms bEndSecond

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bEndThird {n : Nat} (u b : Nat) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*u+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*b+2)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*u+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ ∧ CoreNoEThree n 7 := by

  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*u+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,2*b+1)::R⟩ := .next h (by core_step)
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*u+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*b+1)::R⟩ := .next h1 (by core_step)
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h2 (by core_step)
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*u+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h3 (by core_step)
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*u+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*b+1)::R⟩ := .next h4 (by core_step)
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*u+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h5 (by core_step)
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*u+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h6 (by core_step)
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  exact ⟨h7,e7⟩

#print axioms bEndThird

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bEndRedistribute {n : Nat} (u b : Nat) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*u+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*b+2)::R⟩) :
    MacroAt (n+31) ⟨.mBR,(.W,1)::(.O,1)::[],(.O,2)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ ∧ CoreNoEThree n 31 := by

  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*u+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,2*b+1)::R⟩ := .next h (by core_step)
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*u+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*b+1)::R⟩ := .next h1 (by core_step)
  have e2 := coreNoEThreeExtend (k := 1) h2 (by rintro _ ⟨_,he⟩; cases he) e1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*u+2)::(.O,1)::(.W,2*b+1)::R⟩ := .next h2 (by core_step)
  have e3 := coreNoEThreeExtend (k := 2) h3 (by rintro _ ⟨_,he⟩; cases he) e2
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*u+2)::(.O,1)::(.W,2*b+1)::R⟩ := .next h3 (by core_step)
  have e4 := coreNoEThreeExtend (k := 3) h4 (by intro hm; cases hm) e3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*u+2)::(.O,1)::(.W,2*b+1)::R⟩ := .next h4 (by core_step)
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*u+2)::(.O,1)::(.W,2*b+1)::R⟩ := .next h5 (by core_step)
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,1)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*u+2)::(.O,1)::(.W,2*b+1)::R⟩ := .next h6 (by core_step)
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::[],(.O,0)::(.Z,0)::(.W,2*u+2)::(.O,1)::(.W,2*b+1)::R⟩ := .next h7 (by core_step)
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::[],(.Z,1)::(.W,2*u+2)::(.O,1)::(.W,2*b+1)::R⟩ := .next h8 (by core_step)
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,2)::[],(.O,0)::(.Z,1)::(.W,2*u+2)::(.O,1)::(.W,2*b+1)::R⟩ := .next h9 (by core_step)
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,0)::[],(.W,2*u+2)::(.O,1)::(.W,2*b+1)::R⟩ := .next h10 (by core_step)
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,0)::[],(.O,2)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h11 (by core_step)
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h12 (by core_step)
  have e13 := coreNoEThreeExtend (k := 12) h13 (by rintro _ ⟨_,he⟩; cases he) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,0)::[],(.W,1)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h13 (by core_step)
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mCL,[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h14 (by core_step)
  have e15 := coreNoEThreeExtend (k := 14) h15 (by intro hm; cases hm) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h15 (by core_step)
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::[],(.Z,1)::(.W,1)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h16 (by core_step)
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,1)::(.W,1)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h17 (by core_step)
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mBR,(.O,1)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h18 (by core_step)
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mCL,(.O,1)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h19 (by core_step)
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mEL,(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h20 (by core_step)
  have e21 := coreNoEThreeExtend (k := 20) h21 (by rintro _ ⟨_,he⟩; cases he) e20
  have h22 : MacroAt (n+22) ⟨.mCL,(.O,0)::[],(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h21 (by core_step)
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mBR,[],(.O,1)::(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h22 (by core_step)
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mAR,(.O,0)::(.W,0)::[],(.O,1)::(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h23 (by core_step)
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  have h25 : MacroAt (n+25) ⟨.mFL,(.O,0)::(.W,0)::[],(.Z,0)::(.O,0)::(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h24 (by core_step)
  have e25 := coreNoEThreeExtend (k := 24) h25 (by intro hm; cases hm) e24
  have h26 : MacroAt (n+26) ⟨.mBR,(.O,2)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h25 (by core_step)
  have e26 := coreNoEThreeExtend (k := 25) h26 (by intro hm; cases hm) e25
  have h27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::[],(.O,0)::(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h26 (by core_step)
  have e27 := coreNoEThreeExtend (k := 26) h27 (by intro hm; cases hm) e26
  have h28 : MacroAt (n+28) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::[],(.Z,0)::(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h27 (by core_step)
  have e28 := coreNoEThreeExtend (k := 27) h28 (by intro hm; cases hm) e27
  have h29 : MacroAt (n+29) ⟨.mBR,(.O,3)::[],(.O,0)::(.Z,0)::(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h28 (by core_step)
  have e29 := coreNoEThreeExtend (k := 28) h29 (by intro hm; cases hm) e28
  have h30 : MacroAt (n+30) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h29 (by core_step)
  have e30 := coreNoEThreeExtend (k := 29) h30 (by intro hm; cases hm) e29
  have h31 : MacroAt (n+31) ⟨.mBR,(.W,1)::(.O,1)::[],(.O,2)::(.W,2*u+1)::(.O,1)::(.W,2*b+1)::R⟩ := .next h30 (by core_step)
  have e31 := coreNoEThreeExtend (k := 30) h31 (by intro hm; cases hm) e30
  exact ⟨h31,e31⟩

#print axioms bEndRedistribute

private theorem clockOddHead (j b : Nat) (R : List Nat) (h : ClockBudget j (b::R)) :
    ∃ a : Nat, b=2*a+1 := by
  have P : b%2=1 := by cases R <;> exact (show b%2=1 from by first | exact h | exact h.1)
  exact ⟨b/2,by omega⟩

/-- At the end marker of the first peel pass, one short core and
three full cores spend exactly 14. They feed the intact right stack
into the verified right-to-left redistribution. -/
theorem bEndFirstPeel {n : Nat} (u c : Nat) (R : List Nat)
    (hB : ClockBudget 14 (c::R))
    (h : MacroAt n ⟨.mBR,[(.O,2),(.W,0),(.Z,0),(.W,2*u+3),(.O,0),(.W,0),(.O,1)],
      (.O,0)::(.Z,0)::(.O,0)::(.W,c)::corePack R⟩) :
    ∃ d U, clockSweep 14 (c::R)=d::U ∧
      MacroAt (n+(shortCount R.length+3*coreCount R.length+77))
        ⟨.mBR,[(.W,1),(.O,1)],(.O,2)::(.W,2*u+1)::(.O,1)::(.W,d)::corePack U⟩ ∧
      CoreNoEThree n (shortCount R.length+3*coreCount R.length+77) := by
  obtain ⟨b1,R1,s1,P⟩ := shortCorePlanOfBudget c R (clockBudgetMono (by decide : 2≤14) _ hB)
  have l1 : R1.length=R.length := by have H := clockSweep_length 2 (c::R); rw [s1] at H; simpa using H
  have b12 := clockBudgetSweep 2 12 (c::R) (by decide) hB
  rw [s1] at b12
  obtain ⟨a1,rfl⟩ := clockOddHead 12 b1 R1 b12
  obtain ⟨b2,R2,s2,Q⟩ := corePlanOfBudget (2*a1+1) R1 (clockBudgetMono (by decide : 4≤12) _ b12)
  have l2 : R2.length=R.length := by have H := clockSweep_length 4 ((2*a1+1)::R1); rw [s2] at H; simpa [l1] using H
  have b8 := clockBudgetSweep 4 8 ((2*a1+1)::R1) (by decide) b12
  rw [s2] at b8
  obtain ⟨a2,rfl⟩ := clockOddHead 8 b2 R2 b8
  obtain ⟨b3,R3,s3,S⟩ := corePlanOfBudget (2*a2+1) R2 (clockBudgetMono (by decide : 4≤8) _ b8)
  have l3 : R3.length=R.length := by have H := clockSweep_length 4 ((2*a2+1)::R2); rw [s3] at H; simpa [l2] using H
  have b4 := clockBudgetSweep 4 4 ((2*a2+1)::R2) (by decide) b8
  rw [s3] at b4
  obtain ⟨a3,rfl⟩ := clockOddHead 4 b3 R3 b4
  obtain ⟨b4',R4,s4,T⟩ := corePlanOfBudget (2*a3+1) R3 b4
  have b0 := clockBudgetSweep 4 0 ((2*a3+1)::R3) (by decide) b4
  rw [s4] at b0
  obtain ⟨a4,rfl⟩ := clockOddHead 0 b4' R4 b0
  obtain ⟨h0,_,e0⟩ := P.run (2*u+3) _ [(.O,0),(.W,0),(.O,1)] h
  obtain ⟨h1,e1⟩ := bEndBegin u a1 (corePack R1) h0
  obtain ⟨h2,_,e2⟩ := Q.runWithNoEThree (2*u+2) _ [(.Z,0),(.W,0)] h1
  obtain ⟨h3,e3⟩ := bEndSecond u a2 (corePack R2) h2
  obtain ⟨h4,_,e4⟩ := S.runWithNoEThree (2*u+1) _ [(.O,1),(.W,0),(.Z,0),(.O,0)] h3
  obtain ⟨h5,e5⟩ := bEndThird u a3 (corePack R3) h4
  obtain ⟨h6,_,e6⟩ := T.runWithNoEThree (2*u) _ [(.Z,0),(.W,0),(.Z,0),(.O,0)] h5
  obtain ⟨h7,e7⟩ := bEndRedistribute u a4 (corePack R4) h6
  have E1 := coreNoEThreeJoin e0 e1
  have E2 := coreNoEThreeJoin E1 (by simpa [Nat.add_assoc,l1] using e2)
  have E3 := coreNoEThreeJoin E2 (by simpa [Nat.add_assoc,l1] using e3)
  have E4 := coreNoEThreeJoin E3 (by simpa [Nat.add_assoc,l1,l2] using e4)
  have E5 := coreNoEThreeJoin E4 (by simpa [Nat.add_assoc,l1,l2] using e5)
  have E6 := coreNoEThreeJoin E5 (by simpa [Nat.add_assoc,l1,l2,l3] using e6)
  have E7 := coreNoEThreeJoin E6 (by simpa [Nat.add_assoc,l1,l2,l3] using e7)
  have K : shortCount R.length+10+coreCount R.length+29+coreCount R.length+7+coreCount R.length+31 =
      shortCount R.length+3*coreCount R.length+77 := by omega
  refine ⟨2*a4+1,R4,?_,?_,?_⟩
  · rw [show (14:Nat)=2+4+4+4 by decide,←clockSweep_add,←clockSweep_add,←clockSweep_add,s1,s2,s3,s4]
  · rw [←K]
    simpa [Nat.add_assoc,l1,l2,l3] using h7
  · rw [←K]; exact E7

#print axioms bEndFirstPeel
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bRedistributedRestart {n : Nat} (a b c : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::[]⟩) :
    MacroAt (n+51) ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::[]⟩ ∧ CoreShield T n 51 ∧ CoreNoEThree n 51 := by
  have p0 := coreShieldRoot h ⟨[(.W,2*a+3),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩
  have e0 := coreNoEThreeRoot h (by intro hm; cases hm)
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.Z,0),(.W,2*a+3),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p0
  have e1 := coreNoEThreeExtend (k := 0) h1 (by intro hm; cases hm) e0
  have h2 : MacroAt (n+2) ⟨.mBR,(.O,1)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,1),(.Z,0),(.W,2*a+3),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p1
  have e2 := coreNoEThreeExtend (k := 1) h2 (by intro hm; cases hm) e1
  have h3 : MacroAt (n+3) ⟨.mCL,(.O,1)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::[]⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,1),(.Z,0),(.W,2*a+3),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p2
  have e3 := coreNoEThreeExtend (k := 2) h3 (by intro hm; cases hm) e2
  have h4 : MacroAt (n+4) ⟨.mEL,(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::[]⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.Z,0),(.W,2*a+3),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p3
  have e4 := coreNoEThreeExtend (k := 3) h4 (by rintro _ ⟨_,he⟩; cases he) e3
  have h5 : MacroAt (n+5) ⟨.mCL,(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.W,0)::[]⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.W,2*a+3),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p4
  have e5 := coreNoEThreeExtend (k := 4) h5 (by intro hm; cases hm) e4
  have h6 : MacroAt (n+6) ⟨.mAR,(.O,2)::(.W,2*a+2)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.W,0)::[]⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,2),(.W,2*a+2),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p5
  have e6 := coreNoEThreeExtend (k := 5) h6 (by intro hm; cases hm) e5
  have h7 : MacroAt (n+7) ⟨.mFL,(.O,2)::(.W,2*a+2)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.Z,0)::(.W,0)::[]⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,2),(.W,2*a+2),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p6
  have e7 := coreNoEThreeExtend (k := 6) h7 (by intro hm; cases hm) e6
  have h8 : MacroAt (n+8) ⟨.mBR,(.O,2)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,0)::[]⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,2),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p7
  have e8 := coreNoEThreeExtend (k := 7) h8 (by intro hm; cases hm) e7
  have h9 : MacroAt (n+9) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.W,0)::[]⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p8
  have e9 := coreNoEThreeExtend (k := 8) h9 (by intro hm; cases hm) e8
  have h10 : MacroAt (n+10) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.Z,1)::(.W,0)::[]⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p9
  have e10 := coreNoEThreeExtend (k := 9) h10 (by intro hm; cases hm) e9
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,3)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,1)::(.W,0)::[]⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.O,3),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p10
  have e11 := coreNoEThreeExtend (k := 10) h11 (by intro hm; cases hm) e10
  have h12 : MacroAt (n+12) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::[]⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p11
  have e12 := coreNoEThreeExtend (k := 11) h12 (by intro hm; cases hm) e11
  have h13 : MacroAt (n+13) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,2)::[]⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.O,1),(.W,0),(.O,1),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p12
  have e13 := coreNoEThreeExtend (k := 12) h13 (by intro hm; cases hm) e12
  have h14 : MacroAt (n+14) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::(.O,1)::[]⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.W,0),(.O,1),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p13
  have e14 := coreNoEThreeExtend (k := 13) h14 (by rintro _ ⟨_,he⟩; cases he) e13
  have h15 : MacroAt (n+15) ⟨.mEL,(.O,1)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,1)::(.O,1)::[]⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,1),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p14
  have e15 := coreNoEThreeExtend (k := 14) h15 (by rintro _ ⟨_,he⟩; cases he) e14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,1)::(.O,1)::[]⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p15
  have e16 := coreNoEThreeExtend (k := 15) h16 (by intro hm; cases hm) e15
  have h17 : MacroAt (n+17) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,1)::[]⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p16
  have e17 := coreNoEThreeExtend (k := 16) h17 (by intro hm; cases hm) e16
  have h18 : MacroAt (n+18) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.Z,0)::(.O,0)::[]⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,0),(.W,1),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p17
  have e18 := coreNoEThreeExtend (k := 17) h18 (by intro hm; cases hm) e17
  have h19 : MacroAt (n+19) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.O,0)::[]⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,2),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p18
  have e19 := coreNoEThreeExtend (k := 18) h19 (by intro hm; cases hm) e18
  have h20 : MacroAt (n+20) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::[]⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p19
  have e20 := coreNoEThreeExtend (k := 19) h20 (by intro hm; cases hm) e19
  have h21 : MacroAt (n+21) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.O,0),(.W,0),(.O,0),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p20
  have e21 := coreNoEThreeExtend (k := 20) h21 (by intro hm; cases hm) e20
  have h22 : MacroAt (n+22) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::[]⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,3),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p21
  have e22 := coreNoEThreeExtend (k := 21) h22 (by intro hm; cases hm) e21
  have h23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next h22 (by core_step)
  have p23 := coreShieldExtend (k := 22) h23 ⟨[(.O,0),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p22
  have e23 := coreNoEThreeExtend (k := 22) h23 (by intro hm; cases hm) e22
  have h24 : MacroAt (n+24) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next h23 (by core_step)
  have p24 := coreShieldExtend (k := 23) h24 ⟨[(.O,1),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p23
  have e24 := coreNoEThreeExtend (k := 23) h24 (by intro hm; cases hm) e23
  have h25 : MacroAt (n+25) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::[]⟩ := .next h24 (by core_step)
  have p25 := coreShieldExtend (k := 24) h25 ⟨[(.O,1),(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p24
  have e25 := coreNoEThreeExtend (k := 24) h25 (by intro hm; cases hm) e24
  have h26 : MacroAt (n+26) ⟨.mEL,(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::[]⟩ := .next h25 (by core_step)
  have p26 := coreShieldExtend (k := 25) h26 ⟨[(.W,0),(.O,1),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p25
  have e26 := coreNoEThreeExtend (k := 25) h26 (by rintro _ ⟨_,he⟩; cases he) e25
  have h27 : MacroAt (n+27) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,1)::[]⟩ := .next h26 (by core_step)
  have p27 := coreShieldExtend (k := 26) h27 ⟨[(.O,1),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p26
  have e27 := coreNoEThreeExtend (k := 26) h27 (by rintro _ ⟨_,he⟩; cases he) e26
  have h28 : MacroAt (n+28) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,1)::[]⟩ := .next h27 (by core_step)
  have p28 := coreShieldExtend (k := 27) h28 ⟨[(.O,0),(.Z,0),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p27
  have e28 := coreNoEThreeExtend (k := 27) h28 (by intro hm; cases hm) e27
  have h29 : MacroAt (n+29) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next h28 (by core_step)
  have p29 := coreShieldExtend (k := 28) h29 ⟨[(.O,0),(.W,1),(.Z,0),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p28
  have e29 := coreNoEThreeExtend (k := 28) h29 (by intro hm; cases hm) e28
  have h30 : MacroAt (n+30) ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next h29 (by core_step)
  have p30 := coreShieldExtend (k := 29) h30 ⟨[(.O,1),(.W,1),(.Z,0),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p29
  have e30 := coreNoEThreeExtend (k := 29) h30 (by intro hm; cases hm) e29
  have h31 : MacroAt (n+31) ⟨.mCL,(.O,1)::(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::[]⟩ := .next h30 (by core_step)
  have p31 := coreShieldExtend (k := 30) h31 ⟨[(.O,1),(.W,1),(.Z,0),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p30
  have e31 := coreNoEThreeExtend (k := 30) h31 (by intro hm; cases hm) e30
  have h32 : MacroAt (n+32) ⟨.mEL,(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::[]⟩ := .next h31 (by core_step)
  have p32 := coreShieldExtend (k := 31) h32 ⟨[(.W,1),(.Z,0),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p31
  have e32 := coreNoEThreeExtend (k := 31) h32 (by rintro _ ⟨_,he⟩; cases he) e31
  have h33 : MacroAt (n+33) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,2)::[]⟩ := .next h32 (by core_step)
  have p33 := coreShieldExtend (k := 32) h33 ⟨[(.Z,0),(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p32
  have e33 := coreNoEThreeExtend (k := 32) h33 (by rintro _ ⟨_,he⟩; cases he) e32
  have h34 : MacroAt (n+34) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.W,2)::[]⟩ := .next h33 (by core_step)
  have p34 := coreShieldExtend (k := 33) h34 ⟨[(.W,0),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p33
  have e34 := coreNoEThreeExtend (k := 33) h34 (by intro hm; cases hm) e33
  have h35 : MacroAt (n+35) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.W,2)::[]⟩ := .next h34 (by core_step)
  have p35 := coreShieldExtend (k := 34) h35 ⟨[(.O,2),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p34
  have e35 := coreNoEThreeExtend (k := 34) h35 (by intro hm; cases hm) e34
  have h36 : MacroAt (n+36) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.Z,0)::(.W,2)::[]⟩ := .next h35 (by core_step)
  have p36 := coreShieldExtend (k := 35) h36 ⟨[(.O,2),(.Z,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p35
  have e36 := coreNoEThreeExtend (k := 35) h36 (by intro hm; cases hm) e35
  have h37 : MacroAt (n+37) ⟨.mBR,(.O,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2)::[]⟩ := .next h36 (by core_step)
  have p37 := coreShieldExtend (k := 36) h37 ⟨[(.O,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p36
  have e37 := coreNoEThreeExtend (k := 36) h37 (by intro hm; cases hm) e36
  have h38 : MacroAt (n+38) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.W,2)::[]⟩ := .next h37 (by core_step)
  have p38 := coreShieldExtend (k := 37) h38 ⟨[(.O,0),(.Z,0),(.O,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p37
  have e38 := coreNoEThreeExtend (k := 37) h38 (by intro hm; cases hm) e37
  have h39 : MacroAt (n+39) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.Z,1)::(.W,2)::[]⟩ := .next h38 (by core_step)
  have p39 := coreShieldExtend (k := 38) h39 ⟨[(.O,0),(.Z,0),(.O,0),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p38
  have e39 := coreNoEThreeExtend (k := 38) h39 (by intro hm; cases hm) e38
  have h40 : MacroAt (n+40) ⟨.mBR,(.O,1)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,1)::(.W,2)::[]⟩ := .next h39 (by core_step)
  have p40 := coreShieldExtend (k := 39) h40 ⟨[(.O,1),(.W,2*a+1),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p39
  have e40 := coreNoEThreeExtend (k := 39) h40 (by intro hm; cases hm) e39
  have h41 : MacroAt (n+41) ⟨.mBR,(.O,1)::(.W,2*a+2)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,2)::[]⟩ := .next h40 (by core_step)
  have p41 := coreShieldExtend (k := 40) h41 ⟨[(.O,1),(.W,2*a+2),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p40
  have e41 := coreNoEThreeExtend (k := 40) h41 (by intro hm; cases hm) e40
  have h42 : MacroAt (n+42) ⟨.mCL,(.O,1)::(.W,2*a+2)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,2)::(.W,1)::[]⟩ := .next h41 (by core_step)
  have p42 := coreShieldExtend (k := 41) h42 ⟨[(.O,1),(.W,2*a+2),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p41
  have e42 := coreNoEThreeExtend (k := 41) h42 (by intro hm; cases hm) e41
  have h43 : MacroAt (n+43) ⟨.mEL,(.W,2*a+2)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::(.O,1)::(.W,1)::[]⟩ := .next h42 (by core_step)
  have p43 := coreShieldExtend (k := 42) h43 ⟨[(.W,2*a+2),(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p42
  have e43 := coreNoEThreeExtend (k := 42) h43 (by rintro _ ⟨_,he⟩; cases he) e42
  have h44 : MacroAt (n+44) ⟨.mEL,(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.W,2*a+3)::(.O,1)::(.W,1)::[]⟩ := .next h43 (by core_step)
  have p44 := coreShieldExtend (k := 43) h44 ⟨[(.Z,1),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p43
  have e44 := coreNoEThreeExtend (k := 43) h44 (by rintro _ ⟨_,he⟩; cases he) e43
  have h45 : MacroAt (n+45) ⟨.mAR,(.O,0)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.W,2*a+3)::(.O,1)::(.W,1)::[]⟩ := .next h44 (by core_step)
  have p45 := coreShieldExtend (k := 44) h45 ⟨[(.O,0),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p44
  have e45 := coreNoEThreeExtend (k := 44) h45 (by intro hm; cases hm) e44
  have h46 : MacroAt (n+46) ⟨.mFL,(.O,0)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,1)::[]⟩ := .next h45 (by core_step)
  have p46 := coreShieldExtend (k := 45) h46 ⟨[(.O,0),(.W,2*b+3),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p45
  have e46 := coreNoEThreeExtend (k := 45) h46 (by intro hm; cases hm) e45
  have h47 : MacroAt (n+47) ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,1)::[]⟩ := .next h46 (by core_step)
  have p47 := coreShieldExtend (k := 46) h47 ⟨[(.O,2),(.W,2*b+2),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p46
  have e47 := coreNoEThreeExtend (k := 46) h47 (by intro hm; cases hm) e46
  have h48 : MacroAt (n+48) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+1)::T,(.W,2*a+3)::(.O,1)::(.W,1)::[]⟩ := .next h47 (by core_step)
  have p48 := coreShieldExtend (k := 47) h48 ⟨[(.O,0),(.W,0),(.O,0),(.W,2*b+2),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p47
  have e48 := coreNoEThreeExtend (k := 47) h48 (by intro hm; cases hm) e47
  have h49 : MacroAt (n+49) ⟨.mAR,(.O,0)::(.W,2*a+4)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+1)::T,(.O,1)::(.W,1)::[]⟩ := .next h48 (by core_step)
  have p49 := coreShieldExtend (k := 48) h49 ⟨[(.O,0),(.W,2*a+4),(.O,0),(.W,2*b+2),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p48
  have e49 := coreNoEThreeExtend (k := 48) h49 (by intro hm; cases hm) e48
  have h50 : MacroAt (n+50) ⟨.mFL,(.O,0)::(.W,2*a+4)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+1)::T,(.Z,0)::(.O,0)::(.W,1)::[]⟩ := .next h49 (by core_step)
  have p50 := coreShieldExtend (k := 49) h50 ⟨[(.O,0),(.W,2*a+4),(.O,0),(.W,2*b+2),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p49
  have e50 := coreNoEThreeExtend (k := 49) h50 (by intro hm; cases hm) e49
  have h51 : MacroAt (n+51) ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::[]⟩ := .next h50 (by core_step)
  have p51 := coreShieldExtend (k := 50) h51 ⟨[(.O,2),(.W,2*a+3),(.O,0),(.W,2*b+2),(.Z,1),(.W,2*c+1)],by simp,rfl⟩ p50
  have e51 := coreNoEThreeExtend (k := 50) h51 (by intro hm; cases hm) e50
  exact ⟨h51,p51,e51⟩

#print axioms bRedistributedRestart

/-- Returning a finished sweep to the left allows the next pass to
start by reading exactly its first three left words. -/
theorem bRestartPeel {n : Nat} (a b c : Nat) (T : List (TokL × Nat))
    (h : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+1)::T,
      [(.O,0)]⟩) :
    MacroAt (n+188) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::T,
      [(.O,0),(.Z,0),(.O,0),(.W,2*a+1),(.O,1),(.W,9)]⟩ ∧ CoreNoEThree n 188 := by
  obtain ⟨h0,_,e0⟩ := bRedistributedRestart a b c T h
  obtain ⟨h1,_,e1⟩ := (CorePlan.last 0).runWithNoEThree (2*a+1) _
    ((.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+1)::T) h0
  obtain ⟨h2,_,e2⟩ := bPeelShortToTall a b c 2 T [] h1
  obtain ⟨h3,_,e3⟩ := (CorePlan.last 2).runWithNoEThree (2*a) _
    ((.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c)::T) h2
  obtain ⟨h4,_,e4⟩ := bPeelTallToShort a b c 4 T [] h3
  have E1 := coreNoEThreeJoin e0 e1
  have E2 := coreNoEThreeJoin E1 (by simpa [Nat.add_assoc] using e2)
  have E3 := coreNoEThreeJoin E2 (by simpa [Nat.add_assoc] using e3)
  have E4 := coreNoEThreeJoin E3 (by simpa [Nat.add_assoc] using e4)
  exact ⟨by simpa [Nat.add_assoc] using h4,E4⟩

#print axioms bRestartPeel
private theorem redistributeRight_matches (c : Nat) (R : List Nat)
    (h : ClockBudget 0 (c::R)) :
    redistributeRight (c/2) (R.map (· / 2))=(.W,c)::corePack R := by
  induction R generalizing c with
  | nil =>
    have u : c%2=1 := h
    simp [redistributeRight,corePack]
    omega
  | cons r R ih =>
    obtain ⟨h0,_,ht⟩ := h
    have hc : 2*(c/2)+1=c := by omega
    simpa [redistributeRight,corePack,hc,ih r ht]

/-- The sealed end of one pass closes its four cores and returns all
the resulting even words to the left without inspecting their sizes. -/
theorem bEndFirstPeelToLeft {n : Nat} (u c : Nat) (R : List Nat)
    (hB : ClockBudget 14 (c::R))
    (h : MacroAt n ⟨.mBR,[(.O,2),(.W,0),(.Z,0),(.W,2*u+3),(.O,0),(.W,0),(.O,1)],
      (.O,0)::(.Z,0)::(.O,0)::(.W,c)::corePack R⟩) :
    ∃ d U, clockSweep 14 (c::R)=d::U ∧
      MacroAt (n+(shortCount R.length+3*coreCount R.length+77+7*(R.length+2)))
        ⟨.mBR,redistributeLeft 1 [(.O,1)] (u::d/2::U.map (· /2)),[(.O,0)]⟩ ∧
      CoreNoEThree n (shortCount R.length+3*coreCount R.length+77+7*(R.length+2)) := by
  obtain ⟨d,U,hU,h0,q0⟩ := bEndFirstPeel u c R hB h
  have B0 := clockBudgetSweep 14 0 (c::R) (by decide) hB
  rw [hU] at B0
  have len : U.length=R.length := by
    have H := clockSweep_length 14 (c::R); rw [hU] at H; simpa using H
  have P := redistributeRight_matches d U B0
  obtain ⟨h1,q1⟩ := bRedistributeAll 1 u (d/2::U.map (· / 2)) [(.O,1)]
    (by simpa [redistributeRight,P] using h0)
  have QQ := coreNoEThreeJoin q0 q1
  refine ⟨d,U,hU,?_,?_⟩
  · simpa [Nat.add_assoc,len] using h1
  · simpa [Nat.add_assoc,len] using QQ

#print axioms bEndFirstPeelToLeft

/-- The first whole clock pass, beginning at the two-word donor and
finishing at the B boundary after all packed words have returned to
the left. The hypotheses are only arithmetic transfer budgets. -/
theorem dTwoFirstPass {n : Nat} (v p q f u c k : Nat) (xs R : List Nat)
    (plan : PeelPlan (p+1) q xs [2*v+1,17] f (u+1) (c::R) k)
    (h6 : ClockBudget 6 (c::R))
    (h14 : ClockBudget 14 ((2*f+1)::clockSweep 6 (c::R)))
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,2*p+2)::(.Z,1)::(.W,2*q+3)::
        peelLeft [(.Z,1),(.W,1),(.O,1)] xs,
      [(.W,1),(.O,1),(.W,2*v+3),(.O,1),(.W,9)]⟩) :
    ∃ d U, clockSweep 14 ((2*f+1)::clockSweep 6 (c::R))=d::U ∧
      MacroAt (n+(148+k+shortCount R.length+coreCount R.length+31+
        shortCount (R.length+1)+3*coreCount (R.length+1)+77+7*(R.length+3)))
        ⟨.mBR,redistributeLeft 1 [(.O,1)] (u::d/2::U.map (· /2)),[(.O,0)]⟩ := by
  obtain h1 := dTwoEntersPeel v p (q+1) (peelLeft [(.Z,1),(.W,1),(.O,1)] xs)
    (by simpa [Nat.mul_add,Nat.add_assoc] using h)
  obtain ⟨h2,_⟩ := plan.run _ [(.Z,1),(.W,1),(.O,1)]
    (by simpa [peelFrame,corePack,Nat.mul_add,Nat.add_assoc] using h1)
  obtain ⟨d,S,hs,h3,_⟩ := bPeelOne f (u+1) 0 c R [(.O,1)] h6
    (by simpa [peelFrame,Nat.mul_add,Nat.add_assoc] using h2)
  rw [hs] at h14
  have hslen : S.length=R.length := by
    have H := clockSweep_length 6 (c::R)
    rw [hs] at H
    simpa using H
  obtain ⟨e,U,hU,h4,_⟩ := bEndFirstPeelToLeft u (2*f+1) (d::S) h14
    (by simpa [corePack,Nat.mul_add,Nat.add_assoc] using h3)
  refine ⟨e,U,by rw [hs,hU],?_⟩
  simpa [hslen,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h4

#print axioms dTwoFirstPass

/-- The charge that pays for k transfers and the final sealed sweep.
Prepending after an ordinary transfer explains the factor four. -/
def peelNeed (k : Nat) : Nat := 16*4^k-2

private theorem peelNeed_succ (k : Nat) : peelNeed (k+1)=6+4*peelNeed k := by
  have P : 1≤4^k := Nat.one_le_pow _ _ (by decide)
  unfold peelNeed
  rw [Nat.pow_succ]
  omega

/-- Each new left word that will become the first right word has
enough fuel for all its remaining right-stack transfers. -/
def peelInsertBudget : Nat → Nat → List Nat → Prop
  | p, q, [] => 14≤2*p ∧ 1≤q
  | p, q, s::xs => peelNeed (xs.length+1)≤2*p ∧ peelInsertBudget q s xs

/-- The geometric budget synthesizes the entire middle of the first
pass, rather than assuming a caller supplied a correct plan. -/
theorem mintPeelPlan (xs : List Nat) (p q c : Nat) (R : List Nat)
    (hI : peelInsertBudget p q xs)
    (hB : ClockBudget (peelNeed (xs.length+1)) (c::R)) :
    ∃ f u d U k, PeelPlan p q xs (c::R) f (u+1) (d::U) k ∧
      ClockBudget 6 (d::U) ∧ ClockBudget 14 ((2*f+1)::clockSweep 6 (d::U)) := by
  induction xs generalizing p q c R with
  | nil =>
    obtain ⟨hp,hq⟩ := hI
    obtain ⟨u,rfl⟩ : ∃ u, q=u+1 := ⟨q-1,by omega⟩
    change ClockBudget 62 (c::R) at hB
    have H := clockBudgetSweep 6 56 (c::R) (by decide) hB
    cases he : clockSweep 6 (c::R) with
    | nil => rw [he] at H; exact H.elim
    | cons d U =>
      have B : ClockBudget 14 ((2*p+1)::d::U) := by
        rw [he] at H
        exact ⟨by omega,by omega,H⟩
      exact ⟨p,u,c,R,0,.nil p (u+1) c R,clockBudgetMono (by decide : 6≤62) _ hB,by simpa [he] using B⟩
  | cons s xs ih =>
    obtain ⟨hp,hrest⟩ := hI
    change ClockBudget (peelNeed ((xs.length+1)+1)) (c::R) at hB
    rw [peelNeed_succ] at hB
    have h6 := clockBudgetMono (by omega : 6≤6+4*peelNeed (xs.length+1)) _ hB
    have H := clockBudgetSweep 6 (4*peelNeed (xs.length+1)) (c::R) (by decide) hB
    cases he : clockSweep 6 (c::R) with
    | nil => rw [he] at H; exact H.elim
    | cons d U =>
      have B : ClockBudget (peelNeed (xs.length+1)) ((2*p+1)::d::U) := by
        rw [he] at H
        exact ⟨by omega,by omega,H⟩
      obtain ⟨f,u,z,V,k,P,H6,H14⟩ := ih q s (2*p+1) (d::U) hrest B
      exact ⟨f,u,z,V,_,.cons h6 he P,H6,H14⟩

#print axioms mintPeelPlan

theorem PeelPlan.lengthAndTime {p q f g k : Nat} {xs I J : List Nat}
    (P : PeelPlan p q xs I f g J k) :
    J.length=I.length+xs.length ∧
      k+xs.length+36*4^(I.length-1)=36*4^(J.length-1) := by
  induction P with
  | nil => simp
  | @cons p q s c d f g xs R U V k budget sweep rest ih =>
    have len : U.length=R.length := by
      have L := clockSweep_length 6 (c::R)
      rw [sweep] at L
      simpa using L
    obtain ⟨lenV,time⟩ := ih
    simp [len] at lenV time ⊢
    constructor
    · omega
    · rw [Nat.pow_succ] at time
      have s := shortCount_formula R.length
      have t := coreCount_formula R.length
      omega

/-- A D2 packet satisfying the geometric first-pass budget reaches the
returned left packet after exactly 18*4^(h+1)+6*h+20 macro boundaries,
where h is its number of left words. No supplied execution plan or
literal time counter is trusted. -/
theorem dTwoFirstPassOfBudget {n : Nat} (v p q : Nat) (xs : List Nat)
    (hI : peelInsertBudget (p+1) q xs)
    (hB : ClockBudget (peelNeed (xs.length+1)) [2*v+1,17])
    (h : MacroAt n ⟨.mEL,(.O,2)::(.W,2*p+2)::(.Z,1)::(.W,2*q+3)::
        peelLeft [(.Z,1),(.W,1),(.O,1)] xs,
      [(.W,1),(.O,1),(.W,2*v+3),(.O,1),(.W,9)]⟩) :
    ∃ (u d : Nat) (U : List Nat),
      MacroAt (n+(18*4^(xs.length+4)+6*xs.length+38))
        ⟨.mBR,redistributeLeft 1 [(.O,1)] (u::d/2::U.map (· /2)),[(.O,0)]⟩ := by
  obtain ⟨f,u,c,R,k,P,h6,h14⟩ := mintPeelPlan xs (p+1) q (2*v+1) [17] hI hB
  obtain ⟨d,U,_,hU⟩ := dTwoFirstPass v p q f u c k xs R P h6 h14 h
  obtain ⟨LL,KK⟩ := P.lengthAndTime
  simp at LL KK
  have LR : R.length=xs.length+1 := by omega
  have S1 := shortCount_formula R.length
  have T1 := coreCount_formula R.length
  have S2 := shortCount_formula (R.length+1)
  have T2 := coreCount_formula (R.length+1)
  rw [LR,Nat.pow_succ] at S2 T2
  rw [LR] at S1 T1 KK
  have exponent : 4^(xs.length+4)=4^(xs.length+1)*64 := by
    rw [show xs.length+4=(xs.length+1)+3 by omega,Nat.pow_add]
  refine ⟨u,d,U,?_⟩
  rw [exponent]
  have C : 148+k+shortCount R.length+coreCount R.length+31+
      shortCount (R.length+1)+3*coreCount (R.length+1)+77+7*(R.length+3)=
      18*(4^(xs.length+1)*64)+6*xs.length+38 := by
    rw [LR] at ⊢
    omega
  rwa [←C]

#print axioms PeelPlan.lengthAndTime
#print axioms dTwoFirstPassOfBudget

/-- The same pass from a redistributed B packet, with the 188-step
restart in place of the 148-step donor entry. -/
theorem bRestartedPassOfBudget {n : Nat} (a p q : Nat) (xs : List Nat)
    (hI : peelInsertBudget p q xs)
    (hB : ClockBudget (peelNeed (xs.length+1)) [2*a+1,9])
    (h : MacroAt n ⟨.mBR,(.W,2*a+3)::(.Z,1)::(.W,2*p+3)::(.Z,1)::(.W,2*q+3)::
        peelLeft [(.Z,1),(.W,1),(.O,1)] xs,[(.O,0)]⟩) :
    ∃ (u d : Nat) (U : List Nat),
      MacroAt (n+(18*4^(xs.length+4)+6*xs.length+78))
        ⟨.mBR,redistributeLeft 1 [(.O,1)] (u::d/2::U.map (· /2)),[(.O,0)]⟩ := by
  obtain ⟨h0,_⟩ := bRestartPeel a p (q+1) (peelLeft [(.Z,1),(.W,1),(.O,1)] xs)
    (by simpa [Nat.mul_add,Nat.add_assoc] using h)
  obtain ⟨f,u,c,R,k,P,h6,h14⟩ := mintPeelPlan xs p q (2*a+1) [9] hI hB
  obtain ⟨h2,_⟩ := P.run _ [(.Z,1),(.W,1),(.O,1)]
    (by simpa [peelFrame,corePack,Nat.mul_add,Nat.add_assoc] using h0)
  obtain ⟨d,S,hs,h3,_⟩ := bPeelOne f (u+1) 0 c R [(.O,1)] h6
    (by simpa [peelFrame,Nat.mul_add,Nat.add_assoc] using h2)
  rw [hs] at h14
  have LI : S.length=R.length := by
    have H := clockSweep_length 6 (c::R)
    rw [hs] at H
    simpa using H
  obtain ⟨e,U,_,h4,_⟩ := bEndFirstPeelToLeft u (2*f+1) (d::S) h14
    (by simpa [corePack,Nat.mul_add,Nat.add_assoc] using h3)
  obtain ⟨LL,KK⟩ := P.lengthAndTime
  simp at LL KK
  have LR : R.length=xs.length+1 := by omega
  have LC : S.length=xs.length+1 := LI.trans LR
  have S1 := shortCount_formula R.length
  have T1 := coreCount_formula R.length
  have S2 := shortCount_formula (S.length+1)
  have T2 := coreCount_formula (S.length+1)
  rw [LC,Nat.pow_succ] at S2 T2
  rw [LR] at S1 T1 KK
  have exponent : 4^(xs.length+4)=4^(xs.length+1)*64 := by
    rw [show xs.length+4=(xs.length+1)+3 by omega,Nat.pow_add]
  refine ⟨u,e,U,?_⟩
  have C : 188+k+(shortCount R.length+coreCount R.length+31)+
      (shortCount (d::S).length+3*coreCount (d::S).length+77+7*((d::S).length+2))=
      18*4^(xs.length+4)+6*xs.length+78 := by
    simp [LR,LC,exponent,Nat.add_comm] at *
    omega
  rw [←C]
  simpa [Nat.add_assoc] using h4

#print axioms bRestartedPassOfBudget
