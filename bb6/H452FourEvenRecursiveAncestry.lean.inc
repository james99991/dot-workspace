set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem packetEnter {n : Nat} (a : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::T,(.W,2*a+11)::(.O,1)::R⟩) :
    MacroAt (n+3) ⟨.mBR,(.O,2)::(.W,2*a+11)::(.O,1)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩ ∧ CoreShield T n 3 := by
  have p0 := coreShieldRoot h ⟨[(.O,0),(.W,0),(.O,1)],by simp,rfl⟩
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,2*a+12)::(.O,1)::T,(.O,1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.W,2*a+12),(.O,1)],by simp,rfl⟩ p0
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,2*a+12)::(.O,1)::T,(.Z,0)::(.O,0)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.W,2*a+12),(.O,1)],by simp,rfl⟩ p1
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,2)::(.W,2*a+11)::(.O,1)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,2),(.W,2*a+11),(.O,1)],by simp,rfl⟩ p2
  exact ⟨h3,p3⟩

#print axioms packetEnter

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem packetFirstTurn {n : Nat} (a b : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+10)::(.O,1)::(.W,0)::T,(.W,b+1)::R⟩) :
    MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::T,(.W,2*a+11)::(.O,1)::(.W,b)::R⟩ ∧ CoreShield T n 4 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*a+10),(.O,1),(.W,0)],by simp,rfl⟩
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+10)::(.O,1)::(.W,0)::T,(.O,2)::(.W,b)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*a+10),(.O,1),(.W,0)],by simp,rfl⟩ p0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+10)::(.O,1)::(.W,0)::T,(.W,0)::(.O,1)::(.W,b)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*a+10),(.O,1),(.W,0)],by simp,rfl⟩ p1
  have h3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,0)::T,(.W,2*a+11)::(.O,1)::(.W,b)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,1),(.W,0)],by simp,rfl⟩ p2
  have h4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::T,(.W,2*a+11)::(.O,1)::(.W,b)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.Z,0),(.W,0)],by simp,rfl⟩ p3
  exact ⟨h4,p4⟩

#print axioms packetFirstTurn

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem packetSecondEnter {n : Nat} (a : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::T,(.W,2*a+11)::(.O,1)::R⟩) :
    MacroAt (n+3) ⟨.mBR,(.O,2)::(.W,2*a+10)::(.Z,0)::(.W,0)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩ ∧ CoreShield T n 3 := by
  have p0 := coreShieldRoot h ⟨[(.O,0),(.Z,0),(.W,0)],by simp,rfl⟩
  have h1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,2*a+11)::(.Z,0)::(.W,0)::T,(.O,1)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,0),(.W,2*a+11),(.Z,0),(.W,0)],by simp,rfl⟩ p0
  have h2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,2*a+11)::(.Z,0)::(.W,0)::T,(.Z,0)::(.O,0)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,0),(.W,2*a+11),(.Z,0),(.W,0)],by simp,rfl⟩ p1
  have h3 : MacroAt (n+3) ⟨.mBR,(.O,2)::(.W,2*a+10)::(.Z,0)::(.W,0)::T,(.O,0)::(.Z,0)::(.O,0)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,2),(.W,2*a+10),(.Z,0),(.W,0)],by simp,rfl⟩ p2
  exact ⟨h3,p3⟩

#print axioms packetSecondEnter

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem packetSecondTurn {n : Nat} (a b : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+9)::(.Z,0)::(.W,0)::T,(.W,b+1)::R⟩) :
    MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::T,(.W,2*a+10)::(.O,1)::(.W,b)::R⟩ ∧ CoreShield T n 3 := by
  have p0 := coreShieldRoot h ⟨[(.O,1),(.W,2*a+9),(.Z,0),(.W,0)],by simp,rfl⟩
  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+9)::(.Z,0)::(.W,0)::T,(.O,2)::(.W,b)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.O,1),(.W,2*a+9),(.Z,0),(.W,0)],by simp,rfl⟩ p0
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+9)::(.Z,0)::(.W,0)::T,(.W,0)::(.O,1)::(.W,b)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.W,2*a+9),(.Z,0),(.W,0)],by simp,rfl⟩ p1
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::T,(.W,2*a+10)::(.O,1)::(.W,b)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.Z,0),(.W,0)],by simp,rfl⟩ p2
  exact ⟨h3,p3⟩

#print axioms packetSecondTurn

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem deepPacketFeedsArbitraryClock {n : Nat} (a v k : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v+2)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.W,2*a+10)::R⟩) :
    MacroAt (n+22) ⟨.mEL,(.O,2)::(.W,k)::T,(.W,1)::(.O,1)::(.W,2*v+3)::(.O,1)::(.W,2*a+9)::R⟩ ∧ CoreShield T n 22 := by
  have p0 := coreShieldRoot h ⟨[(.Z,0),(.W,0),(.Z,0),(.W,2*v+2),(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩
  have h1 : MacroAt (n+1) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*v+2)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.O,0)::(.W,2*a+10)::R⟩ := .next h (by core_step)
  have p1 := coreShieldExtend (k := 0) h1 ⟨[(.W,0),(.Z,0),(.W,2*v+2),(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p0
  have h2 : MacroAt (n+2) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*v+2)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.O,0)::(.W,2*a+10)::R⟩ := .next h1 (by core_step)
  have p2 := coreShieldExtend (k := 1) h2 ⟨[(.O,2),(.Z,0),(.W,2*v+2),(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p1
  have h3 : MacroAt (n+3) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*v+2)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.Z,0)::(.W,2*a+10)::R⟩ := .next h2 (by core_step)
  have p3 := coreShieldExtend (k := 2) h3 ⟨[(.O,2),(.Z,0),(.W,2*v+2),(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p2
  have h4 : MacroAt (n+4) ⟨.mBR,(.O,0)::(.W,2*v+2)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+10)::R⟩ := .next h3 (by core_step)
  have p4 := coreShieldExtend (k := 3) h4 ⟨[(.O,0),(.W,2*v+2),(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p3
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*v+2)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.O,0)::(.Z,0)::(.W,2*a+10)::R⟩ := .next h4 (by core_step)
  have p5 := coreShieldExtend (k := 4) h5 ⟨[(.O,0),(.Z,0),(.O,0),(.W,2*v+2),(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p4
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*v+2)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.Z,1)::(.W,2*a+10)::R⟩ := .next h5 (by core_step)
  have p6 := coreShieldExtend (k := 5) h6 ⟨[(.O,0),(.Z,0),(.O,0),(.W,2*v+2),(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p5
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,1)::(.W,2*v+2)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.O,0)::(.Z,1)::(.W,2*a+10)::R⟩ := .next h6 (by core_step)
  have p7 := coreShieldExtend (k := 6) h7 ⟨[(.O,1),(.W,2*v+2),(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p6
  have h8 : MacroAt (n+8) ⟨.mBR,(.O,1)::(.W,2*v+3)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.W,2*a+10)::R⟩ := .next h7 (by core_step)
  have p8 := coreShieldExtend (k := 7) h8 ⟨[(.O,1),(.W,2*v+3),(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p7
  have h9 : MacroAt (n+9) ⟨.mCL,(.O,1)::(.W,2*v+3)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.O,2)::(.W,2*a+9)::R⟩ := .next h8 (by core_step)
  have p9 := coreShieldExtend (k := 8) h9 ⟨[(.O,1),(.W,2*v+3),(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p8
  have h10 : MacroAt (n+10) ⟨.mEL,(.W,2*v+3)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.W,0)::(.O,1)::(.W,2*a+9)::R⟩ := .next h9 (by core_step)
  have p10 := coreShieldExtend (k := 9) h10 ⟨[(.W,2*v+3),(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p9
  have h11 : MacroAt (n+11) ⟨.mEL,(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,(.W,2*v+4)::(.O,1)::(.W,2*a+9)::R⟩ := .next h10 (by core_step)
  have p11 := coreShieldExtend (k := 10) h11 ⟨[(.Z,0),(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p10
  have h12 : MacroAt (n+12) ⟨.mCL,(.W,1)::(.O,0)::(.W,k)::T,(.O,0)::(.W,2*v+4)::(.O,1)::(.W,2*a+9)::R⟩ := .next h11 (by core_step)
  have p12 := coreShieldExtend (k := 11) h12 ⟨[(.W,1),(.O,0),(.W,k)],by simp,rfl⟩ p11
  have h13 : MacroAt (n+13) ⟨.mAR,(.O,2)::(.W,0)::(.O,0)::(.W,k)::T,(.O,0)::(.W,2*v+4)::(.O,1)::(.W,2*a+9)::R⟩ := .next h12 (by core_step)
  have p13 := coreShieldExtend (k := 12) h13 ⟨[(.O,2),(.W,0),(.O,0),(.W,k)],by simp,rfl⟩ p12
  have h14 : MacroAt (n+14) ⟨.mFL,(.O,2)::(.W,0)::(.O,0)::(.W,k)::T,(.Z,0)::(.W,2*v+4)::(.O,1)::(.W,2*a+9)::R⟩ := .next h13 (by core_step)
  have p14 := coreShieldExtend (k := 13) h14 ⟨[(.O,2),(.W,0),(.O,0),(.W,k)],by simp,rfl⟩ p13
  have h15 : MacroAt (n+15) ⟨.mBR,(.O,3)::(.W,k)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*v+4)::(.O,1)::(.W,2*a+9)::R⟩ := .next h14 (by core_step)
  have p15 := coreShieldExtend (k := 14) h15 ⟨[(.O,3),(.W,k)],by simp,rfl⟩ p14
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,k)::T,(.O,0)::(.Z,0)::(.W,2*v+4)::(.O,1)::(.W,2*a+9)::R⟩ := .next h15 (by core_step)
  have p16 := coreShieldExtend (k := 15) h16 ⟨[(.O,0),(.W,0),(.O,1),(.W,k)],by simp,rfl⟩ p15
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,0)::(.O,1)::(.W,k)::T,(.Z,1)::(.W,2*v+4)::(.O,1)::(.W,2*a+9)::R⟩ := .next h16 (by core_step)
  have p17 := coreShieldExtend (k := 16) h17 ⟨[(.O,0),(.W,0),(.O,1),(.W,k)],by simp,rfl⟩ p16
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,4)::(.W,k)::T,(.O,0)::(.Z,1)::(.W,2*v+4)::(.O,1)::(.W,2*a+9)::R⟩ := .next h17 (by core_step)
  have p18 := coreShieldExtend (k := 17) h18 ⟨[(.O,4),(.W,k)],by simp,rfl⟩ p17
  have h19 : MacroAt (n+19) ⟨.mBR,(.O,1)::(.W,0)::(.O,2)::(.W,k)::T,(.W,2*v+4)::(.O,1)::(.W,2*a+9)::R⟩ := .next h18 (by core_step)
  have p19 := coreShieldExtend (k := 18) h19 ⟨[(.O,1),(.W,0),(.O,2),(.W,k)],by simp,rfl⟩ p18
  have h20 : MacroAt (n+20) ⟨.mCL,(.O,1)::(.W,0)::(.O,2)::(.W,k)::T,(.O,2)::(.W,2*v+3)::(.O,1)::(.W,2*a+9)::R⟩ := .next h19 (by core_step)
  have p20 := coreShieldExtend (k := 19) h20 ⟨[(.O,1),(.W,0),(.O,2),(.W,k)],by simp,rfl⟩ p19
  have h21 : MacroAt (n+21) ⟨.mEL,(.W,0)::(.O,2)::(.W,k)::T,(.W,0)::(.O,1)::(.W,2*v+3)::(.O,1)::(.W,2*a+9)::R⟩ := .next h20 (by core_step)
  have p21 := coreShieldExtend (k := 20) h21 ⟨[(.W,0),(.O,2),(.W,k)],by simp,rfl⟩ p20
  have h22 : MacroAt (n+22) ⟨.mEL,(.O,2)::(.W,k)::T,(.W,1)::(.O,1)::(.W,2*v+3)::(.O,1)::(.W,2*a+9)::R⟩ := .next h21 (by core_step)
  have p22 := coreShieldExtend (k := 21) h22 ⟨[(.O,2),(.W,k)],by simp,rfl⟩ p21
  exact ⟨h22,p22⟩

#print axioms deepPacketFeedsArbitraryClock

def packetDonorCount (n : Nat) : Nat := 18+3+coreCount n+4+3+coreCount n+3+22

theorem packetDonorCount_formula (n : Nat) : packetDonorCount n=144*4^n+15 := by
  unfold packetDonorCount
  have h := coreCount_formula n
  omega

set_option maxHeartbeats 3000000 in
/-- The buried packet feeds a donor with an arbitrary finite alternating
right tail. The ancestry itself uses two of the compressed core calls. -/
theorem cArbitraryPacketFeedsClock {n : Nat} (v a b k : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (hb : ClockBudget 8 (b::R))
    (h : MacroAt n ⟨.mCL,(.W,2*v+4)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,
      (.O,0)::(.W,2*a+12)::(.O,1)::(.W,b)::corePack R⟩) :
    ∃ d S, clockSweep 8 (b::R)=d::S ∧
      MacroAt (n+packetDonorCount R.length)
        ⟨.mEL,(.O,2)::(.W,k)::T,(.W,1)::(.O,1)::(.W,2*v+3)::(.O,1)::(.W,2*a+9)::(.O,1)::(.W,d)::corePack S⟩ := by
  let L : List (TokL × Nat) := (.Z,0)::(.W,2*v+2)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T
  obtain ⟨_,_,h18⟩ := cWordPacketCopiesAndShortens (2*v+2) (2*a+11) _ _ h
  obtain ⟨h0,_⟩ := packetEnter a ((.W,0)::L) ((.W,b)::corePack R) h18
  obtain ⟨d1,S1,hs1,p1⟩ := corePlanOfBudget b R (clockBudgetMono (by decide : 4≤8) _ hb)
  have hl1 : S1.length=R.length := by
    have hh := clockSweep_length 4 (b::R)
    rw [hs1] at hh
    simpa using hh
  have hbd2 := clockBudgetSweep 4 4 (b::R) (by decide) hb
  rw [hs1] at hbd2
  obtain ⟨d2,S2,hs2,p2⟩ := corePlanOfBudget d1 S1 hbd2
  obtain ⟨h1,_⟩ := p1.run (2*a+9) _ ((.O,1)::(.W,0)::L) h0
  obtain ⟨h2,_⟩ := packetFirstTurn a d1 L (corePack S1) h1
  obtain ⟨h3,_⟩ := packetSecondEnter a L ((.W,d1)::corePack S1) h2
  obtain ⟨h4,_⟩ := p2.run (2*a+8) _ ((.Z,0)::(.W,0)::L) h3
  obtain ⟨h5,_⟩ := packetSecondTurn a d2 L (corePack S2) h4
  obtain ⟨h6,_⟩ := deepPacketFeedsArbitraryClock a v k T ((.O,1)::(.W,d2)::corePack S2) h5
  have hs : clockSweep 8 (b::R)=d2::S2 := by
    calc
      _ = clockSweep 4 (clockSweep 4 (b::R)) := by rw [clockSweep_add]
      _ = _ := by rw [hs1,hs2]
  exact ⟨d2,S2,hs,by simpa [packetDonorCount,Nat.add_assoc,hl1] using h6⟩

#print axioms cArbitraryPacketFeedsClock

def packetRecoveryCount (n : Nat) : Nat := packetDonorCount n+fullClockCount (n+1)

theorem packetRecoveryCount_formula (n : Nat) : packetRecoveryCount n=720*4^n+3 := by
  unfold packetRecoveryCount
  rw [packetDonorCount_formula]
  have h := fullClockCount_formula (n+1)
  rw [Nat.pow_succ] at h
  omega

set_option maxHeartbeats 3500000 in
/-- Uniform recovery from the earlier C state, not just from the donor.
The old right tail pays a total charge of 40 at its first position,
quadrupling at each deeper position. -/
theorem cArbitraryPacketThroughRecovery {n : Nat} (v a b k : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (hb : ClockBudget 40 (b::R))
    (h : MacroAt n ⟨.mCL,(.W,2*v+4)::(.Z,0)::(.W,1)::(.O,0)::(.W,k)::T,
      (.O,0)::(.W,2*a+12)::(.O,1)::(.W,b)::corePack R⟩) :
    ∃ d S, clockSweep 40 (b::R)=d::S ∧
      MacroAt (n+packetRecoveryCount R.length)
        ⟨.mAR,(.O,0)::(.W,k+1)::T,
          (.O,0)::(.Z,0)::(.W,2*v+2)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,d)::corePack S⟩ ∧
      ClockQuiet ((.W,k)::T) (n+packetDonorCount R.length) (fullClockCount (R.length+1)) := by
  obtain ⟨d1,S1,hs1,hD⟩ := cArbitraryPacketFeedsClock v a b k R T
    (clockBudgetMono (by decide : 8≤40) _ hb) h
  have hS1 : S1.length=R.length := by
    have hh := clockSweep_length 8 (b::R)
    rw [hs1] at hh
    simpa using hh
  have h32 := clockBudgetSweep 8 32 (b::R) (by decide) hb
  rw [hs1] at h32
  have h8 : ClockBudget 8 ((2*a+9)::d1::S1) := ⟨by omega,by omega,h32⟩
  obtain ⟨e,U,hs2,hA,hQ⟩ := arbitraryEvenClockConsumesX v (2*a+9) k (d1::S1) T h8 hD
  have he : clockSweep 8 ((2*a+9)::d1::S1)=(2*a+1)::clockSweep 32 (d1::S1) := by
    change ((2*a+9)-8)::clockSweep 32 (d1::S1)=_
    congr 1 <;> omega
  rw [he] at hs2
  obtain ⟨he,hU⟩ := List.cons.inj hs2
  subst e
  have hsw : clockSweep 40 (b::R)=U := by
    calc
      _ = clockSweep 32 (clockSweep 8 (b::R)) := by rw [clockSweep_add]
      _ = _ := by rw [hs1,hU]
  cases hU' : U with
  | nil =>
    have hh := clockSweep_length 40 (b::R)
    rw [hsw,hU'] at hh
    cases hh
  | cons d S =>
    refine ⟨d,S,hsw.trans hU',?_,?_⟩
    · simpa [packetRecoveryCount,Nat.add_assoc,hU',hS1,corePack] using hA
    · simpa [hS1] using hQ

#print axioms cArbitraryPacketThroughRecovery
