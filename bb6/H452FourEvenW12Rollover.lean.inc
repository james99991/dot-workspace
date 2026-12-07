set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
/-- Both the Z-separated and O-separated depletion routes use these twelve macros. -/
theorem fDepletedWordSeedsSharedCore {n : Nat} (a x : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,x)::T,(.Z,0)::(.W,2*a+2)::R⟩) :
    MacroAt (n+12) ⟨.mBR,(.O,2)::(.W,x+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::R⟩ := by

  have h1 : MacroAt (n+1) ⟨.mBR,(.O,4)::(.W,x)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+2)::R⟩ := .next h (by core_step)
  have h2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,x)::T,(.O,0)::(.Z,0)::(.W,2*a+2)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,x)::T,(.Z,1)::(.W,2*a+2)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mBR,(.O,5)::(.W,x)::T,(.O,0)::(.Z,1)::(.W,2*a+2)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,x)::T,(.W,2*a+2)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,x)::T,(.O,2)::(.W,2*a+1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mEL,(.W,0)::(.O,3)::(.W,x)::T,(.W,0)::(.O,1)::(.W,2*a+1)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mEL,(.O,3)::(.W,x)::T,(.W,1)::(.O,1)::(.W,2*a+1)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mAR,(.O,0)::(.W,x+1)::T,(.W,1)::(.O,1)::(.W,2*a+1)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.W,x+3)::T,(.O,1)::(.W,2*a+1)::R⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mFL,(.O,0)::(.W,x+3)::T,(.Z,0)::(.O,0)::(.W,2*a+1)::R⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mBR,(.O,2)::(.W,x+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::R⟩ := .next h11 (by core_step)
  exact h12

#print axioms fDepletedWordSeedsSharedCore

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem fThinWordSeedsSmallCore {n : Nat} (a : Nat) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*a+2)::R⟩) :
    MacroAt (n+12) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::R⟩ := by

  have h1 : MacroAt (n+1) ⟨.mBR,(.O,4)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+2)::R⟩ := .next h (by core_step)
  have h2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2*a+2)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,1)::(.W,2*a+2)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mBR,(.O,5)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,1)::(.W,2*a+2)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*a+2)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,2*a+1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mEL,(.W,0)::(.O,3)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*a+1)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mEL,(.O,3)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,2*a+1)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,2*a+1)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.W,3)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*a+1)::R⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*a+1)::R⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mBR,(.O,2)::(.W,2)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::R⟩ := .next h11 (by core_step)
  exact h12

#print axioms fThinWordSeedsSmallCore

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bSmallEndFeedsTail {n : Nat} (a b : Nat) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.O,0)::[],(.W,2*a+2)::(.O,1)::(.W,b)::R⟩) :
    MacroAt (n+15) ⟨.mBR,(.O,2)::(.W,2*a+1)::(.O,1)::(.W,1)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,b)::R⟩ := by

  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,1)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,1)::(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.O,0)::[],(.W,2)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.O,0)::[],(.O,0)::(.W,2)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mBR,[],(.O,1)::(.W,2)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mAR,(.O,0)::(.W,2)::[],(.O,1)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mFL,(.O,0)::(.W,2)::[],(.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mBR,(.O,2)::(.W,1)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::[],(.O,0)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::[],(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,3)::(.W,1)::[],(.O,0)::(.Z,0)::(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::[],(.W,2*a+1)::(.O,1)::(.W,b)::R⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mAR,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,1)::[],(.O,1)::(.W,b)::R⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mFL,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,1)::[],(.Z,0)::(.O,0)::(.W,b)::R⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mBR,(.O,2)::(.W,2*a+1)::(.O,1)::(.W,1)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,b)::R⟩ := .next h14 (by core_step)
  exact h15

#print axioms bSmallEndFeedsTail


/-- The branch at a one-unit marked F word peels one packed
right word into the left and starts a fresh core on the remainder.
This normalizes the actual W12 rollover entry. -/
theorem fThinWordRolloverEntry {n : Nat} (a c : Nat) (R : List Nat)
    (B : ClockBudget 4 ((2*a+1)::c::R))
    (h : MacroAt n ⟨.mFL,[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.O,0)],
      (.Z,0)::(.W,2*a+2)::corePack (c::R)⟩) :
    ∃ b d S, clockSweep 4 ((2*a+1)::c::R)=(2*b+1)::d::S ∧
      MacroAt (n+coreCount (R.length+1)+27)
      ⟨.mBR,[(.O,2),(.W,2*b+1),(.O,1),(.W,1)],
        (.O,0)::(.Z,0)::(.O,0)::(.W,d)::corePack S⟩ := by
  have H := fThinWordSeedsSmallCore a (corePack (c::R)) h
  obtain ⟨b,U,S,P⟩ := corePlanOfBudget (2*a+1) (c::R) B
  have B0 := clockBudgetSweep 4 0 ((2*a+1)::c::R) (by decide) B
  rw [S] at B0
  have qodd : b%2=1 := by cases U <;> exact (show b%2=1 from by first | exact B0 | exact B0.1)
  obtain ⟨b',rfl⟩ : ∃ t,b=2*t+1 := ⟨b/2,by omega⟩
  have LU : U.length=R.length+1 := by
    have H := clockSweep_length 4 ((2*a+1)::c::R)
    rw [S] at H
    simpa using H
  cases U with
  | nil => simp at LU
  | cons d U =>
    obtain ⟨h0,_,_⟩ := P.runWithNoEThree 0 _ [(.Z,0),(.O,0)] H
    have h1 := bSmallEndFeedsTail b' d (corePack U) (by simpa [corePack] using h0)
    refine ⟨b',d,U,S,?_⟩
    rw [show n+coreCount (R.length+1)+27=n+12+coreCount (R.length+1)+15 by omega]
    exact h1

#print axioms fThinWordRolloverEntry
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3500000 in
theorem bRolloverShiftEndMarker {n : Nat} (a b : Nat) (R : List (TokR × Nat))
    (h : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,1)::[],(.W,2*b+2)::R⟩) :
    MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := by

  have h1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,1)::[],(.O,2)::(.W,2*b+1)::R⟩ := .next h (by core_step)
  have h2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+3)::(.Z,0)::(.W,1)::[],(.W,0)::(.O,1)::(.W,2*b+1)::R⟩ := .next h1 (by core_step)
  have h3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::[],(.W,2*a+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h2 (by core_step)
  have h4 : MacroAt (n+4) ⟨.mCL,(.W,1)::[],(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h3 (by core_step)
  have h5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::[],(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h4 (by core_step)
  have h6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::[],(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h5 (by core_step)
  have h7 : MacroAt (n+7) ⟨.mBR,(.O,2)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h6 (by core_step)
  have h8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h7 (by core_step)
  have h9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::[],(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h8 (by core_step)
  have h10 : MacroAt (n+10) ⟨.mBR,(.O,3)::[],(.O,0)::(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h9 (by core_step)
  have h11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::[],(.W,2*a+4)::(.O,1)::(.W,2*b+1)::R⟩ := .next h10 (by core_step)
  have h12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::[],(.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h11 (by core_step)
  have h13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h12 (by core_step)
  have h14 : MacroAt (n+14) ⟨.mEL,(.O,1)::[],(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h13 (by core_step)
  have h15 : MacroAt (n+15) ⟨.mAR,(.O,0)::[],(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h14 (by core_step)
  have h16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::[],(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h15 (by core_step)
  have h17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::[],(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h16 (by core_step)
  have h18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h17 (by core_step)
  have h19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::[],(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h18 (by core_step)
  have h20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::[],(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h19 (by core_step)
  have h21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::[],(.O,0)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h20 (by core_step)
  have h22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::[],(.W,2*a+3)::(.O,1)::(.W,2*b+1)::R⟩ := .next h21 (by core_step)
  have h23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,0)::[],(.O,1)::(.W,2*b+1)::R⟩ := .next h22 (by core_step)
  have h24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,0)::[],(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h23 (by core_step)
  have h25 : MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := .next h24 (by core_step)
  exact h25

#print axioms bRolloverShiftEndMarker

private theorem planReservedFour (reserve c : Nat) (R : List Nat)
    (B : ClockBudget (4+reserve) (c::R)) :
    ∃ a S, clockSweep 4 (c::R)=(2*a+1)::S ∧ S.length=R.length ∧
      ClockBudget reserve ((2*a+1)::S) ∧
      CorePlan c (corePack R) (2*a+2) (corePack S) (coreCount R.length) := by
  obtain ⟨d,S,hd,P⟩ := corePlanOfBudget c R (clockBudgetMono (by omega : 4≤4+reserve) _ B)
  have E := clockBudgetSweep 4 reserve (c::R) (by decide) B
  rw [hd] at E
  have P0 : d%2=1 := by cases S <;> exact (show d%2=1 from by first | exact E | exact E.1)
  have L := clockSweep_length 4 (c::R)
  rw [hd] at L
  obtain ⟨a,rfl⟩ : ∃ a,d=2*a+1 := ⟨d/2,by omega⟩
  exact ⟨a,S,hd,by simpa using L,E,P⟩

/-- After the F/O5 opening, the new left word fuels six
consecutive core sweeps while the end-marker is rebuilt. -/
theorem bW12SixToRedistribute {n : Nat} (u b : Nat) (R : List Nat)
    (B : ClockBudget 24 (b::R))
    (h : MacroAt n ⟨.mBR,[(.O,2),(.W,2*u+7),(.O,1),(.W,1)],
      (.O,0)::(.Z,0)::(.O,0)::(.W,b)::corePack R⟩) :
    ∃ d U, clockSweep 24 (b::R)=d::U ∧
      MacroAt (n+(6*coreCount R.length+106))
        ⟨.mBR,[(.W,1),(.O,1)],(.O,2)::(.W,2*u+1)::(.O,1)::(.W,d)::corePack U⟩ := by
  obtain ⟨a1,R1,s1,l1,B1,P1⟩ := planReservedFour 20 b R B
  obtain ⟨a2,R2,s2,l2,B2,P2⟩ := planReservedFour 16 (2*a1+1) R1 B1
  obtain ⟨a3,R3,s3,l3,B3,P3⟩ := planReservedFour 12 (2*a2+1) R2 B2
  obtain ⟨a4,R4,s4,l4,B4,P4⟩ := planReservedFour 8 (2*a3+1) R3 B3
  obtain ⟨a5,R5,s5,l5,B5,P5⟩ := planReservedFour 4 (2*a4+1) R4 B4
  obtain ⟨a6,R6,s6,_,_,P6⟩ := planReservedFour 0 (2*a5+1) R5 B5
  obtain ⟨h0,_,e0⟩ := P1.runWithNoEThree (2*u+5) _ [(.O,1),(.W,1)] h
  obtain ⟨h1,_,e1⟩ := coreTurn (u+3) (2*a1+1) 1 [] (corePack R1)
    (by simpa only [Nat.mul_add,Nat.add_assoc] using h0)
  obtain ⟨h2,_,e2⟩ := P2.runWithNoEThree (2*u+4) _ [(.Z,0),(.W,1)]
    (by simpa only [Nat.mul_add,Nat.add_assoc] using h1)
  have h3 := bRolloverShiftEndMarker (u+1) a2 (corePack R2)
    (by simpa only [Nat.mul_add,Nat.add_assoc] using h2)
  obtain ⟨h4,_,e4⟩ := P3.runWithNoEThree (2*u+3) _ [(.O,1),(.W,0)]
    (by simpa only [Nat.mul_add,Nat.add_assoc] using h3)
  obtain ⟨h5,_,e5⟩ := coreTurn (u+2) (2*a3+1) 0 [] (corePack R3)
    (by simpa only [Nat.mul_add,Nat.add_assoc] using h4)
  obtain ⟨h6,_,e6⟩ := P4.runWithNoEThree (2*u+2) _ [(.Z,0),(.W,0)]
    (by simpa only [Nat.mul_add,Nat.add_assoc] using h5)
  obtain ⟨h7,e7⟩ := bEndSecond u a4 (corePack R4) h6
  obtain ⟨h8,_,e8⟩ := P5.runWithNoEThree (2*u+1) _ [(.O,1),(.W,0),(.Z,0),(.O,0)] h7
  obtain ⟨h9,e9⟩ := bEndThird u a5 (corePack R5) h8
  obtain ⟨h10,_,e10⟩ := P6.runWithNoEThree (2*u) _ [(.Z,0),(.W,0),(.Z,0),(.O,0)] h9
  obtain ⟨h11,e11⟩ := bEndRedistribute u a6 (corePack R6) h10
  have K : coreCount R.length+7+coreCount R.length+25+coreCount R.length+7+
      coreCount R.length+29+coreCount R.length+7+coreCount R.length+31=6*coreCount R.length+106 := by omega
  refine ⟨2*a6+1,R6,?_,?_⟩
  · rw [show (24:Nat)=4+4+4+4+4+4 by decide,
      ←clockSweep_add,←clockSweep_add,←clockSweep_add,←clockSweep_add,←clockSweep_add,s1,s2,s3,s4,s5,s6]
  · rw [←K]
    simpa [Nat.add_assoc,l1,l2,l3,l4,l5] using h11

#print axioms bW12SixToRedistribute

private theorem r12Pack_matches (c : Nat) (R : List Nat)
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

/-- First complete sweep of the observed W12 rollover, after the
split occurs at F with its marked word of width one. The deeper
words spend forty while the front word is carried separately. -/
theorem fThinWordRolloverPass {n : Nat} (a c : Nat) (R : List Nat)
    (ha : 5≤a)
    (B : ClockBudget 4 ((2*a+1)::c::R))
    (BR : ClockBudget 40 (c::R))
    (h : MacroAt n ⟨.mFL,[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.O,0)],
      (.Z,0)::(.W,2*a+2)::corePack (c::R)⟩) :
    ∃ d U, clockSweep 40 (c::R)=d::U ∧
      MacroAt (n+(720*4^R.length+7*(R.length+2)))
        ⟨.mBR,redistributeLeft 1 [(.O,1)] ((a-5)::d/2::U.map (· /2)),[(.O,0)]⟩ := by
  obtain ⟨b,e,S,hS,h0⟩ := fThinWordRolloverEntry a c R B h
  have E : clockSweep 4 ((2*a+1)::c::R)=(2*a+1-4)::clockSweep 16 (c::R) := rfl
  rw [E] at hS
  obtain ⟨HB,HS⟩ := List.cons.inj hS
  have J : 2*b+1=2*(a-5)+7 := by omega
  have CB := clockBudgetSweep 16 24 (c::R) (by decide) BR
  rw [HS] at CB
  obtain ⟨d,U,hU,h1⟩ := bW12SixToRedistribute (a-5) e S CB (by rwa [←J])
  have Hlen : S.length=R.length := by
    have G := clockSweep_length 16 (c::R)
    rw [HS] at G
    simpa using G
  have Ulen : U.length=R.length := by
    have G := clockSweep_length 24 (e::S)
    rw [hU] at G
    simpa [Hlen] using G
  have T := clockBudgetSweep 24 0 (e::S) (by decide) CB
  rw [hU] at T
  have pack := r12Pack_matches d U T
  obtain ⟨h2,_⟩ := bRedistributeAll 1 (a-5) (d/2::U.map (· / 2)) [(.O,1)]
    (by simpa [redistributeRight,pack] using h1)
  have K : coreCount (R.length+1)+27+(6*coreCount S.length+106)+7*(R.length+2)
      = 720*4^R.length+7*(R.length+2) := by
    rw [Hlen]
    have K1 := coreCount_formula R.length
    have K2 := coreCount_formula (R.length+1)
    rw [Nat.pow_succ] at K2
    omega
  refine ⟨d,U,?_,?_⟩
  · rw [show (40:Nat)=16+24 by decide,←clockSweep_add,HS,hU]
  · rw [←K]
    simpa [Nat.add_assoc,Ulen] using h2

#print axioms fThinWordRolloverPass
set_option maxRecDepth 8192 in
/-- The two normal sweeps after the W12 rollover's first returned
packet, followed by the last D2 connector. The shape here is the
one with the exhausted penultimate word removed. -/
theorem bW12RolloverRejoin {n : Nat} (x y : Nat) (xs : List Nat)
    (h : MacroAt n ⟨.mBR,passWidthStack
      ((20480*arcPow xs+15465)::(11264*arcPow xs-3865)::(13056*arcPow xs-319)::(1216*arcPow xs-25)::
        geoWidths 8 (x::y::xs)) passBase,[(.O,0)]⟩) :
    MacroAt (n+(1474560*arcPow xs+12*xs.length+382))
      ⟨.mEL,(.O,2)::passWidthStack
         ((12288*arcPow xs+15464)::(9216*arcPow xs-3865)::(12544*arcPow xs-319)::(1088*arcPow xs-25)::
           geoWidths 0 (x::y::xs)) passBase,
       [(.W,1),(.O,1),(.W,65536*arcPow xs-1),(.O,1),(.W,9)]⟩ := by
  let P := arcPow xs
  have Pp : 1≤P := arcPow_pos xs
  let L := x::y::xs
  let D := 608*P-14
  let S := D::geoArgs 4 L
  have Slen : S.length=xs.length+3 := by simp [S,L,Nat.add_assoc]
  have spow : arcPow S=64*P := by
    change 4^S.length=64*(4^xs.length)
    rw [Slen,Nat.pow_add,Nat.mul_comm]
  have Lpow : arcPow L=16*P := by
    change 4^(xs.length+2)=16*(4^xs.length)
    rw [Nat.pow_add,Nat.mul_comm]
  have G := geoArgs_budget 4 L (by decide)
  have BI : peelInsertBudget (5632*P-1934) (6528*P-161) S := by
    apply peelBudget_of_args
    have I1 : 2*4^((6528*P-161)::S).length≤(5632*P-1934)+1 := by
      rw [List.length_cons,Slen,show xs.length+3+1=xs.length+4 by omega,Nat.pow_add]
      change 2*(P*256)≤_
      omega
    have I2 : 2*4^S.length≤(6528*P-161)+1 := by
      change 2*arcPow S≤_
      rw [spow]; omega
    have I3 : 2*4^(geoArgs 4 L).length≤D+1 := by
      rw [geoArgs_length]; change 2*arcPow L≤_
      rw [Lpow]; dsimp [D]; omega
    exact ⟨I1,I2,I3,G⟩
  have BC : ClockBudget (peelNeed (S.length+1)) [2*(10240*P+7731)+1,9] := by
    refine ⟨by omega,?_,by change 9%2=1; decide⟩
    unfold peelNeed; rw [Nat.pow_succ]
    change 16*(arcPow S*4)-2<_
    rw [spow]; omega
  have HL := geoWidths_peelLeft 4 L passBase (by decide)
  have h1 := bRestartClosedExact (10240*P+7731) (5632*P-1934) (6528*P-161) S BI BC (by
    simp only [S,peelLeft,←HL,
      show 2*(10240*P+7731)+3=20480*P+15465 by omega,
      show 2*(5632*P-1934)+3=11264*P-3865 by omega,
      show 2*(6528*P-161)+3=13056*P-319 by omega,
      show 2*D+3=1216*P-25 by dsimp [D]; omega]
    simpa only [P,L,passWidthStack,List.foldr_cons] using h)
  have R1 : (clockSweep (64*arcPow S-2) [2*(10240*P+7731)+1,9]).reverse =
      [16384*P+1,16384*P+15465] := by
    rw [spow]
    change [9+4*(64*(64*P)-2),2*(10240*P+7731)+1-(64*(64*P)-2)]=_
    simp only [List.cons.injEq,and_true]
    constructor <;> omega
  have Q1 : sealedDebit ((5632*P-1934)::(6528*P-161)::S)=
      (10240*P-3865)::(12800*P-319)::(1152*P-25)::geoWidths 4 L := by
    have Sn : S≠[] := by simp [S]
    rw [sealedDebit_cons2 _ _ Sn]
    have X : 16*4^S.length=1024*P := by change 16*arcPow S=_; rw [spow]; omega
    have Y : 16*4^(S.length-1)=256*P := by
      rw [Slen,show xs.length+3-1=xs.length+2 by omega,Nat.pow_add]
      change 16*(P*16)=_; omega
    rw [X,Y]
    have W : geoArgs 4 L≠[] := by simp [L,geoArgs]
    rw [show S=D::geoArgs 4 L by rfl,sealedDebit_cons_of_nonempty _ W,geoArgs_sealed 4 L (by decide)]
    rw [geoArgs_length]
    have K : 16*4^(L.length-1)=64*P := by
      simp only [L,List.length_cons,Nat.add_sub_cancel,Nat.pow_succ]
      change 16*(P*4)=_; omega
    rw [K]
    simp only [List.cons.injEq,and_true,D]
    repeat' constructor <;> omega
  rw [R1,Q1,Slen,spow] at h1
  let D2 := 6400*P-161
  let E2 := 576*P-14
  let U := D2::E2::geoArgs 2 L
  have Ulen : U.length=xs.length+4 := by simp [U,L,Nat.add_assoc]
  have upow : arcPow U=256*P := by
    change 4^U.length=256*(4^xs.length)
    rw [Ulen,Nat.pow_add,Nat.mul_comm]
  have G2 := geoArgs_budget 2 L (by decide)
  have BI2 : peelInsertBudget (8192*P+7731) (5120*P-1934) U := by
    apply peelBudget_of_args
    have I1 : 2*4^((5120*P-1934)::U).length≤(8192*P+7731)+1 := by
      rw [List.length_cons,Nat.pow_succ]
      change 2*(arcPow U*4)≤_
      rw [upow]; omega
    have I2 : 2*4^U.length≤(5120*P-1934)+1 := by
      change 2*arcPow U≤_
      rw [upow]; omega
    have I3 : 2*4^(E2::geoArgs 2 L).length≤D2+1 := by
      rw [List.length_cons,geoArgs_length,Nat.pow_succ]
      change 2*(arcPow L*4)≤_
      rw [Lpow]; dsimp [D2]; omega
    have I4 : 2*4^(geoArgs 2 L).length≤E2+1 := by
      rw [geoArgs_length]; change 2*arcPow L≤_
      rw [Lpow]; dsimp [E2]; omega
    exact ⟨I1,I2,I3,I4,G2⟩
  have BC2 : ClockBudget (peelNeed (U.length+1)) [2*(8192*P-1)+1,9] := by
    refine ⟨by omega,?_,by change 9%2=1; decide⟩
    unfold peelNeed; rw [Nat.pow_succ]
    change 16*(arcPow U*4)-2<_
    rw [upow]; omega
  have HL2 := geoWidths_peelLeft 2 L passBase (by decide)
  have h2 := bRestartClosedExact (8192*P-1) (8192*P+7731) (5120*P-1934) U BI2 BC2 (by
    simp only [U,peelLeft,←HL2,
      show 2*(8192*P-1)+3=16384*P+1 by omega,
      show 2*(8192*P+7731)+3=16384*P+15465 by omega,
      show 2*(5120*P-1934)+3=10240*P-3865 by omega,
      show 2*D2+3=12800*P-319 by dsimp [D2]; omega,
      show 2*E2+3=1152*P-25 by dsimp [E2]; omega]
    simpa only [P,L,passWidthStack,List.foldr_cons,List.cons_append,List.nil_append] using h1)
  have R2 : (clockSweep (64*arcPow U-2) [2*(8192*P-1)+1,9]).reverse =
      [65536*P+1,1] := by
    rw [upow]
    change [9+4*(64*(256*P)-2),2*(8192*P-1)+1-(64*(256*P)-2)]=_
    simp only [List.cons.injEq,and_true]
    constructor <;> omega
  have Q2 : sealedDebit ((8192*P+7731)::(5120*P-1934)::U)=
      (12288*P+15465)::(9216*P-3865)::(12544*P-319)::(1088*P-25)::geoWidths 0 L := by
    have Un : U≠[] := by simp [U]
    rw [sealedDebit_cons2 _ _ Un]
    have X : 16*4^U.length=4096*P := by change 16*arcPow U=_; rw [upow]; omega
    have Y : 16*4^(U.length-1)=1024*P := by
      rw [Ulen,show xs.length+4-1=xs.length+3 by omega,Nat.pow_add]
      change 16*(P*64)=_; omega
    rw [X,Y]
    have W : geoArgs 2 L≠[] := by simp [L,geoArgs]
    rw [show U=D2::E2::geoArgs 2 L by rfl,sealedDebit_cons2 _ _ W,geoArgs_sealed 2 L (by decide),geoArgs_length]
    have K1 : 16*4^L.length=256*P := by change 16*arcPow L=_; rw [Lpow]; omega
    have K2 : 16*4^(L.length-1)=64*P := by
      simp only [L,List.length_cons,Nat.add_sub_cancel,Nat.pow_succ]
      change 16*(P*4)=_; omega
    rw [K1,K2]
    simp only [List.cons.injEq,and_true,D2,E2,show (2:Nat)*2-4=0 by decide]
    repeat' constructor <;> omega
  rw [R2,Q2,Ulen,upow] at h2
  have h3 := bLastPacketToD2 (32768*P-1) (6144*P+7732)
    ((.Z,1)::passWidthStack ((9216*P-3865)::(12544*P-319)::(1088*P-25)::geoWidths 0 L) passBase)
    (by simpa only [passWidthStack,List.foldr_cons,List.cons_append,List.nil_append,
      show 2*(32768*P-1)+3=65536*P+1 by omega,
      show 2*(6144*P+7732)+1=12288*P+15465 by omega] using h2)
  have T : n+(4608*(64*P)+6*(xs.length+3)+78)+(4608*(256*P)+6*(xs.length+4)+78)+184
      =n+(1474560*P+12*xs.length+382) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    change n+(294912*P+6*(xs.length+3)+78)+(1179648*P+6*(xs.length+4)+78)+184=_
    omega
  rw [T,show 2*(32768*P-1)+1=65536*P-1 by omega,
    show 2*(6144*P+7732)=12288*P+15464 by omega] at h3
  exact h3

#print axioms bW12RolloverRejoin
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Full tail of the authentic W12 rollover, from its exact F split.
The odd front word is carried separately; the nonempty suffix leaves
a three-pass return to D2 at sixty-four times the opening scale. -/
theorem fW12PostSplitToD2 {n : Nat} (x y t : Nat) (xs : List Nat)
    (h : MacroAt n ⟨.mFL,[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.O,0)],
      (.Z,0)::(.W,2*t+20)::corePack
        ((geoWidths 72 (x::y::xs)).reverse ++
          [5504*arcPow xs-25,54784*arcPow xs-319,55296*arcPow xs-3865,40960*arcPow xs+15465])⟩) :
    MacroAt (n+(6635520*arcPow xs+19*xs.length+443))
      ⟨.mEL,(.O,2)::passWidthStack
        ((49152*arcPow xs+15464)::(36864*arcPow xs-3865)::(50176*arcPow xs-319)::
          (4352*arcPow xs-25)::geoWidths 0 (x::y::(xs++[t]))) passBase,
      [(.W,1),(.O,1),(.W,262144*arcPow xs-1),(.O,1),(.W,9)]⟩ := by
  let P := arcPow xs
  let W := x::y::xs
  let Q := [5504*P-25,54784*P-319,55296*P-3865,40960*P+15465]
  let L := (geoWidths 72 W).reverse++Q
  have Pp : 1≤P := arcPow_pos xs
  have WP : arcPow W=16*P := by
    change 4^(xs.length+2)=16*4^xs.length
    rw [Nat.pow_add,Nat.mul_comm]
  have LL : L.length=xs.length+6 := by simp [L,W,Q,Nat.add_assoc]
  have BQ : ClockBudget (40*4^W.length) Q := by
    change ClockBudget (40*arcPow W) Q
    rw [WP]
    refine ⟨by omega,by omega,⟨by omega,by omega,⟨by omega,by omega,?_⟩⟩⟩
    change (40960*P+15465)%2=1
    omega
  have B := clockBudget_reverseGeo 72 40 W Q (by decide) (by decide) (by simp [Q]) BQ
  have C : clockSweep 40 L =
      (geoWidths 32 W).reverse ++ [4864*P-25,52224*P-319,45056*P-3865,81920*P+15465] := by
    change clockSweep 40 ((geoWidths 72 W).reverse++Q)=_
    rw [clockSweep_reverseGeo 72 40 W Q (by decide) (by simp [Q])]
    change (geoWidths 32 W).reverse++clockSweep (40*arcPow W) Q=_
    rw [WP]
    change (geoWidths 32 W).reverse++[5504*P-25-40*(16*P),54784*P-319-4*(40*(16*P)),
      55296*P-3865-4*(4*(40*(16*P))),40960*P+15465+4*(4*(4*(40*(16*P))))]=_
    rw [show 5504*P-25-40*(16*P)=4864*P-25 by omega,
      show 54784*P-319-4*(40*(16*P))=52224*P-319 by omega,
      show 55296*P-3865-4*(4*(40*(16*P)))=45056*P-3865 by omega,
      show 40960*P+15465+4*(4*(4*(40*(16*P))))=81920*P+15465 by omega]
  cases hL : L with
  | nil => rw [hL] at LL; simp at LL
  | cons c R =>
    have RL : R.length=xs.length+5 := by rw [hL] at LL; simp at LL; omega
    change MacroAt n ⟨.mFL,[(.O,2),(.W,0),(.O,1),(.W,0),(.Z,0),(.O,0)],
      (.Z,0)::(.W,2*(t+9)+2)::corePack L⟩ at h
    change ClockBudget 40 L at B
    rw [hL] at h B C
    have B' : ClockBudget 4 ((2*(t+9)+1)::c::R) :=
      ⟨by omega,by omega,clockBudgetMono (by decide : 16≤40) _ B⟩
    obtain ⟨d,U,hU,h0⟩ := fThinWordRolloverPass (t+9) c R (by omega) B' B h
    have B0 := clockBudgetSweep 40 0 (c::R) (by decide) B
    rw [hU] at B0
    rw [hU] at C
    have A0 : redistributeLeft 1 [(.O,1)] ((t+9-5)::d/2::U.map (· /2)) =
        passWidthStack ((81920*P+15465)::(45056*P-3865)::(52224*P-319)::(4864*P-25)::
          geoWidths 8 (W++[t])) passBase := by
      rw [redistributeLeft_widths]
      change passWidthStack (((t+9-5)::(d::U).map (· /2)).reverse.map (fun k => 2*k+1)) _
        =_
      rw [List.map_reverse,List.map_cons,List.map_map]
      change passWidthStack ((2*(t+9-5)+1)::(d::U).map (fun k => 2*(k/2)+1)).reverse _=_
      rw [restoreHalf_map 0 _ B0,C,List.reverse_cons,List.reverse_append,List.reverse_reverse]
      rw [geoWidths_append]
      have T : (8:Nat)*4^([t] : List Nat).length=32 := rfl
      rw [T]
      simp only [geoWidths,List.length_nil,Nat.pow_zero,Nat.mul_one,passBase]
      have H : 2*(t+9-5)+1=8+2*t+1 := by omega
      rw [H]
      simp [List.append_assoc]
    rw [A0] at h0
    have h1 := bW12RolloverRejoin x y (xs++[t]) (by
      have P4 : arcPow (xs++[t])=4*P := by
        change 4^(xs++[t]).length=4*4^xs.length
        rw [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.pow_succ,Nat.mul_comm]
      rw [P4, ←Nat.mul_assoc, ←Nat.mul_assoc, ←Nat.mul_assoc, ←Nat.mul_assoc]
      exact h0)
    have P4 : arcPow (xs++[t])=4*P := by
      change 4^(xs++[t]).length=4*4^xs.length
      rw [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.pow_succ,Nat.mul_comm]
    have K : n+(720*4^R.length+7*(R.length+2))+
        (1474560*arcPow (xs++[t])+12*(xs++[t]).length+382)=
        n+(6635520*P+19*xs.length+443) := by
      rw [P4,RL,List.length_append,show [t].length=1 by rfl,Nat.pow_add]
      change n+(720*(P*1024)+7*(xs.length+5+2))+(1474560*(4*P)+12*(xs.length+1)+382)=_
      rw [show 720*(P*1024)=737280*P by rw [Nat.mul_comm P,←Nat.mul_assoc],
        show 1474560*(4*P)=5898240*P by rw [←Nat.mul_assoc]]
      omega
    rw [K] at h1
    rw [P4,
      show 12288*(4*P)=49152*P by rw [←Nat.mul_assoc],
      show 9216*(4*P)=36864*P by rw [←Nat.mul_assoc],
      show 12544*(4*P)=50176*P by rw [←Nat.mul_assoc],
      show 1088*(4*P)=4352*P by rw [←Nat.mul_assoc],
      show 65536*(4*P)=262144*P by rw [←Nat.mul_assoc]] at h1
    exact h1

#print axioms fW12PostSplitToD2
