import H452TallMixedFullPath
namespace BB6.H452
/-- Exact branch after the second recovered core, with stored thin width 1. -/
theorem h452TallPostSecondThin1 {n : Nat} (a b d : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.W,d+1)::R⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := by
  have P1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,2)::(.W,d)::R⟩ := .next H (by core_step)
  have P2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+1)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.W,0)::(.O,1)::(.W,d)::R⟩ := .next P1 (by core_step)
  have P3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P2 (by core_step)
  have P4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P3 (by core_step)
  have P5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,1)::(.W,a)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P4 (by core_step)
  have P6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,1)::(.W,a)::T,(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P5 (by core_step)
  have P7 : MacroAt (n+7) ⟨.mBR,(.O,4)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P6 (by core_step)
  have P8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,2)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P7 (by core_step)
  have P9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,2)::(.W,a)::T,(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P8 (by core_step)
  have P10 : MacroAt (n+10) ⟨.mBR,(.O,5)::(.W,a)::T,(.O,0)::(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P9 (by core_step)
  have P11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,3)::(.W,a)::T,(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P10 (by core_step)
  have P12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,3)::(.W,a)::T,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P11 (by core_step)
  have P13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,3)::(.W,a)::T,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P12 (by core_step)
  have P14 : MacroAt (n+14) ⟨.mEL,(.O,3)::(.W,a)::T,(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P13 (by core_step)
  have P15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.W,a+1)::T,(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P14 (by core_step)
  have P16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,a+3)::T,(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P15 (by core_step)
  have P17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,a+3)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P16 (by core_step)
  have P18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,a+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P17 (by core_step)
  exact P18
#print axioms h452TallPostSecondThin1
/-- Exact branch after the second recovered core, with stored thin width 3. -/
theorem h452TallPostSecondThin3 {n : Nat} (a b d : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,3)::(.O,1)::(.W,a)::T,(.W,d+1)::R⟩) :
    MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,d)::R⟩ := by
  have P1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,3)::(.O,1)::(.W,a)::T,(.O,2)::(.W,d)::R⟩ := .next H (by core_step)
  have P2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+1)::(.Z,0)::(.W,3)::(.O,1)::(.W,a)::T,(.W,0)::(.O,1)::(.W,d)::R⟩ := .next P1 (by core_step)
  have P3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,3)::(.O,1)::(.W,a)::T,(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P2 (by core_step)
  have P4 : MacroAt (n+4) ⟨.mCL,(.W,3)::(.O,1)::(.W,a)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P3 (by core_step)
  have P5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2)::(.O,1)::(.W,a)::T,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P4 (by core_step)
  have P6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2)::(.O,1)::(.W,a)::T,(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P5 (by core_step)
  have P7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P6 (by core_step)
  have P8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P7 (by core_step)
  have P9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,a)::T,(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P8 (by core_step)
  have P10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P9 (by core_step)
  have P11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,(.W,2*b+2)::(.O,1)::(.W,d)::R⟩ := .next P10 (by core_step)
  have P12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P11 (by core_step)
  have P13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P12 (by core_step)
  have P14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P13 (by core_step)
  have P15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P14 (by core_step)
  have P16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,1)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P15 (by core_step)
  have P17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P16 (by core_step)
  have P18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P17 (by core_step)
  have P19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P18 (by core_step)
  have P20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P19 (by core_step)
  have P21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P20 (by core_step)
  have P22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.W,2*b+1)::(.O,1)::(.W,d)::R⟩ := .next P21 (by core_step)
  have P23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,1)::(.W,d)::R⟩ := .next P22 (by core_step)
  have P24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.Z,0)::(.O,0)::(.W,d)::R⟩ := .next P23 (by core_step)
  have P25 : MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,d)::R⟩ := .next P24 (by core_step)
  exact P25
#print axioms h452TallPostSecondThin3
/-- The W2 exit can fund a third recovered core even after the
turn adds a nonfinal rail. That new rail pays four units, and the
original right stack supplies the extra sixteen. -/
theorem h452TallW2ThirdRecoveredCore {n a w c : Nat} (R : List Nat)
    (T : List (TokL × Nat)) (Head : 7≤w ∧ w%2=1)
    (Budget : ClockBudget 24 (c::R))
    (H : MacroAt n
       ⟨.mBR,(.O,2)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,w)::(.O,1)::(.W,c)::corePack R⟩) :
    ∃ e U, clockSweep 4 ((w-2)::clockSweep 8 (c::R))=e::U ∧
      MacroAt (n+39+2*coreCount R.length+coreCount (R.length+1))
        ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,e+1)::corePack U⟩ := by
  obtain ⟨d,S,ED,K⟩ := h452TallThinToSecondRecoveredCore R T (Or.inl rfl)
    ⟨by omega,Head.2⟩ (clockBudgetMono (by decide : 8≤24) _ Budget) H
  have E : 2*((w-3)/2)+1=w-2 := by omega
  have J := h452TallPostSecondThin1 a ((w-3)/2) d T (corePack S)
    (by simpa only [E] using K)
  rw [E] at J
  have B : ClockBudget 16 (d::S) := by
    have B0 := clockBudgetSweep 8 16 (c::R) (by decide) Budget
    rwa [ED] at B0
  have C : ClockBudget 4 ((w-2)::d::S) :=
    ⟨by omega,by omega,B⟩
  obtain ⟨e,U,EU,P⟩ := corePlanOfBudget (w-2) (d::S) C
  have J' : MacroAt (n+21+2*coreCount R.length+18)
      ⟨.mBR,(.O,2)::(.W,a+2)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,w-2)::corePack (d::S)⟩ := J
  obtain ⟨G,_,_⟩ := P.runWithNoEThree a _ _ J'
  have Len : S.length=R.length := by
    have X := clockSweep_length 8 (c::R)
    rw [ED] at X
    simpa using X
  have Len' : (d::S).length=R.length+1 := by simp [Len]
  have Time : n+21+2*coreCount R.length+18+coreCount (d::S).length =
      n+39+2*coreCount R.length+coreCount (R.length+1) := by rw [Len']; omega
  exact ⟨e,U,by rw [ED]; exact EU,by simpa only [Time] using G⟩

/-- The W4 turn does not grow the right stack. Twelve units in the
original stack fund all three recovered cores on this branch. -/
theorem h452TallW4ThirdRecoveredCore {n a w c : Nat} (R : List Nat)
    (T : List (TokL × Nat)) (Head : 5≤w ∧ w%2=1)
    (Budget : ClockBudget 12 (c::R))
    (H : MacroAt n
       ⟨.mBR,(.O,2)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,3)::(.O,1)::(.W,w)::(.O,1)::(.W,c)::corePack R⟩) :
    ∃ e U, clockSweep 12 (c::R)=e::U ∧
      MacroAt (n+46+3*coreCount R.length)
        ⟨.mBR,(.O,1)::(.W,w-3)::(.O,1)::(.W,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,a)::T,
          (.W,e+1)::corePack U⟩ := by
  obtain ⟨d,S,ED,K⟩ := h452TallThinToSecondRecoveredCore R T (Or.inr rfl)
    ⟨by omega,Head.2⟩ (clockBudgetMono (by decide : 8≤12) _ Budget) H
  have E : 2*((w-3)/2)+1=w-2 := by omega
  have J := h452TallPostSecondThin3 a ((w-3)/2) d T (corePack S)
    (by simpa only [E] using K)
  rw [E] at J
  have B : ClockBudget 4 (d::S) := by
    have B0 := clockBudgetSweep 8 4 (c::R) (by decide) Budget
    rwa [ED] at B0
  obtain ⟨e,U,EU,P⟩ := corePlanOfBudget d S B
  have Start : w-4+2=w-2 := by omega
  have End : w-4+1=w-3 := by omega
  rw [←Start] at J
  obtain ⟨G,_,_⟩ := P.runWithNoEThree (w-4) _ _ J
  have Len : S.length=R.length := by
    have X := clockSweep_length 8 (c::R)
    rw [ED] at X
    simpa using X
  have Time : n+21+2*coreCount R.length+25+coreCount S.length =
      n+46+3*coreCount R.length := by rw [Len]; omega
  refine ⟨e,U,?_,by simpa only [End,Time] using G⟩
  change clockSweep (8+4) (c::R)=e::U
  rw [←clockSweep_add,ED,EU]

#print axioms h452TallW2ThirdRecoveredCore
#print axioms h452TallW4ThirdRecoveredCore
end BB6.H452
