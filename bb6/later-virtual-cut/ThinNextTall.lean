import MixedD2ThroughThinLink
namespace BB6.H452
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
section
theorem bH452NormalizeTallSeven {n : Nat} (a b p : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+8)::(.O,1)::(.W,2*b+8)::T,(.W,2*p+8)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a+8)::(.Z,0)::(.W,2*b+8)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+7)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+8)::(.O,1)::(.W,2*b+8)::T,(.O,2)::(.W,2*p+7)::R⟩ := .next H0 (by h452_normal_literal)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+8)::(.O,1)::(.W,2*b+8)::T,(.W,0)::(.O,1)::(.W,2*p+7)::R⟩ := .next H1 (by h452_normal_literal)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,2*b+8)::T,(.W,2*a+9)::(.O,1)::(.W,2*p+7)::R⟩ := .next H2 (by h452_normal_literal)
  have H4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+8)::T,(.W,2*a+9)::(.O,1)::(.W,2*p+7)::R⟩ := .next H3 (by h452_normal_literal)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*a+9)::(.Z,0)::(.W,2*b+8)::T,(.O,1)::(.W,2*p+7)::R⟩ := .next H4 (by h452_normal_literal)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*a+9)::(.Z,0)::(.W,2*b+8)::T,(.Z,0)::(.O,0)::(.W,2*p+7)::R⟩ := .next H5 (by h452_normal_literal)
  exact .next H6 (by h452_normal_literal)

#print axioms bH452NormalizeTallSeven

theorem bH452NormalizeTallTwentyFive {n : Nat} (a b p : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+7)::(.Z,0)::(.W,2*b+8)::(.Z,0)::(.W,0)::T,(.W,2*p+8)::R⟩) :
    MacroAt (n+25) ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+7)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+7)::(.Z,0)::(.W,2*b+8)::(.Z,0)::(.W,0)::T,(.O,2)::(.W,2*p+7)::R⟩ := .next H0 (by h452_normal_literal)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+7)::(.Z,0)::(.W,2*b+8)::(.Z,0)::(.W,0)::T,(.W,0)::(.O,1)::(.W,2*p+7)::R⟩ := .next H1 (by h452_normal_literal)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*b+8)::(.Z,0)::(.W,0)::T,(.W,2*a+8)::(.O,1)::(.W,2*p+7)::R⟩ := .next H2 (by h452_normal_literal)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,2*b+8)::(.Z,0)::(.W,0)::T,(.O,0)::(.W,2*a+8)::(.O,1)::(.W,2*p+7)::R⟩ := .next H3 (by h452_normal_literal)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*b+7)::(.Z,0)::(.W,0)::T,(.O,0)::(.W,2*a+8)::(.O,1)::(.W,2*p+7)::R⟩ := .next H4 (by h452_normal_literal)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*b+7)::(.Z,0)::(.W,0)::T,(.Z,0)::(.W,2*a+8)::(.O,1)::(.W,2*p+7)::R⟩ := .next H5 (by h452_normal_literal)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+8)::(.O,1)::(.W,2*p+7)::R⟩ := .next H6 (by h452_normal_literal)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.O,0)::(.Z,0)::(.W,2*a+8)::(.O,1)::(.W,2*p+7)::R⟩ := .next H7 (by h452_normal_literal)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.Z,1)::(.W,2*a+8)::(.O,1)::(.W,2*p+7)::R⟩ := .next H8 (by h452_normal_literal)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.O,0)::(.Z,1)::(.W,2*a+8)::(.O,1)::(.W,2*p+7)::R⟩ := .next H9 (by h452_normal_literal)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.W,2*a+8)::(.O,1)::(.W,2*p+7)::R⟩ := .next H10 (by h452_normal_literal)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,2*p+7)::R⟩ := .next H11 (by h452_normal_literal)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.W,0)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,2*p+7)::R⟩ := .next H12 (by h452_normal_literal)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.W,1)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,2*p+7)::R⟩ := .next H13 (by h452_normal_literal)
  have H15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.W,1)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,2*p+7)::R⟩ := .next H14 (by h452_normal_literal)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.O,1)::(.W,2*a+7)::(.O,1)::(.W,2*p+7)::R⟩ := .next H15 (by h452_normal_literal)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.Z,0)::(.O,0)::(.W,2*a+7)::(.O,1)::(.W,2*p+7)::R⟩ := .next H16 (by h452_normal_literal)
  have H18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+7)::(.O,1)::(.W,2*p+7)::R⟩ := .next H17 (by h452_normal_literal)
  have H19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.O,0)::(.W,2*a+7)::(.O,1)::(.W,2*p+7)::R⟩ := .next H18 (by h452_normal_literal)
  have H20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,2*p+7)::R⟩ := .next H19 (by h452_normal_literal)
  have H21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.O,0)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,2*p+7)::R⟩ := .next H20 (by h452_normal_literal)
  have H22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.W,2*a+7)::(.O,1)::(.W,2*p+7)::R⟩ := .next H21 (by h452_normal_literal)
  have H23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,2*a+8)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.O,1)::(.W,2*p+7)::R⟩ := .next H22 (by h452_normal_literal)
  have H24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,2*a+8)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,(.Z,0)::(.O,0)::(.W,2*p+7)::R⟩ := .next H23 (by h452_normal_literal)
  exact .next H24 (by h452_normal_literal)

#print axioms bH452NormalizeTallTwentyFive

theorem bH452NormalizeTallFourteen {n : Nat} (a b p q : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+6)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,2*p+8)::(.O,1)::(.W,2*q+7)::R⟩) :
    MacroAt (n+14) ⟨.mBR,(.O,2)::(.W,2*p+7)::(.O,1)::(.W,2*a+6)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*q+7)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+6)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,2)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::R⟩ := .next H0 (by h452_normal_literal)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+6)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,0)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::R⟩ := .next H1 (by h452_normal_literal)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,2*a+7)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::R⟩ := .next H2 (by h452_normal_literal)
  have H4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,2*a+7)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::R⟩ := .next H3 (by h452_normal_literal)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*a+7)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::R⟩ := .next H4 (by h452_normal_literal)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*a+7)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.Z,0)::(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::R⟩ := .next H5 (by h452_normal_literal)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a+6)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::R⟩ := .next H6 (by h452_normal_literal)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+6)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::R⟩ := .next H7 (by h452_normal_literal)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+6)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.Z,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::R⟩ := .next H8 (by h452_normal_literal)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*a+6)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.Z,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::R⟩ := .next H9 (by h452_normal_literal)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+6)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,2*p+7)::(.O,1)::(.W,2*q+7)::R⟩ := .next H10 (by h452_normal_literal)
  have H12 : MacroAt (n+12) ⟨.mAR,(.O,0)::(.W,2*p+8)::(.O,1)::(.W,2*a+6)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,1)::(.W,2*q+7)::R⟩ := .next H11 (by h452_normal_literal)
  have H13 : MacroAt (n+13) ⟨.mFL,(.O,0)::(.W,2*p+8)::(.O,1)::(.W,2*a+6)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.Z,0)::(.O,0)::(.W,2*q+7)::R⟩ := .next H12 (by h452_normal_literal)
  exact .next H13 (by h452_normal_literal)

#print axioms bH452NormalizeTallFourteen

end
section
set_option linter.unusedSimpArgs false
theorem h452NormalizeTallSweep2 (p q : Nat) (R : List Nat) (N : R≠[]) :
    clockSweep 4 (p::q::R)=(p-4)::(q-16)::clockSweep 64 R := by
  cases R with
  | nil => exact (N rfl).elim
  | cons r R => rfl

/-- A stable normalization descent cell pays three tall cores, one
at each of the same right-rail positions. The 7, 25 and 14 literal
relays consume just the old right head and preserve both old carries. -/
theorem bH452NormalizeThreeTall {n : Nat} (a b p q : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (N : R≠[])
    (B : ClockBudget 12 ((2*p+19)::(2*q+55)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+9)::(.O,1)::(.W,2*b+8)::(.Z,0)::(.W,0)::T,
      oddRelayFeed ((2*p+19)::(2*q+55)::R)⟩) :
    MacroAt (n+3*coreCount (R.length+1)+46)
      ⟨.mBR,(.O,2)::(.W,2*p+7)::(.O,1)::(.W,2*a+6)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+6)::
          (.Z,0)::(.W,0)::T,
        oddRelayFeed ((2*q+7)::clockSweep 192 R)⟩ := by
  let U := (2*p+19)::(2*q+55)::R
  let V := (2*p+15)::(2*q+39)::clockSweep 64 R
  let X := (2*p+11)::(2*q+23)::clockSweep 128 R
  let Y := (2*p+7)::(2*q+7)::clockSweep 192 R
  let K := coreCount (R.length+1)
  have EN (k : Nat) : clockSweep k R≠[] := by
    intro E
    have Q := clockSweep_length k R
    rw [E] at Q
    exact N (List.length_eq_zero_iff.mp Q.symm)
  have F1 : clockSweep 4 U=V := by
    dsimp [U,V]
    rw [h452NormalizeTallSweep2 _ _ _ N]
    simp only [List.cons.injEq,and_true]
    omega
  have F2 : clockSweep 4 V=X := by
    dsimp [V,X]
    rw [h452NormalizeTallSweep2 _ _ _ (EN 64),clockSweep_add]
    simp only [List.cons.injEq,and_true,Nat.reduceAdd]
    omega
  have F3 : clockSweep 4 X=Y := by
    dsimp [X,Y]
    rw [h452NormalizeTallSweep2 _ _ _ (EN 128),clockSweep_add]
    simp only [List.cons.injEq,and_true,Nat.reduceAdd]
    omega
  have BU : ClockBudget 12 U := B
  have B1 : ClockBudget 8 V := by
    rw [←F1]
    exact clockBudgetSweep 4 8 U (by decide) BU
  have B2 : ClockBudget 4 X := by
    rw [←F2]
    exact clockBudgetSweep 4 4 V (by decide) B1
  have A1 := bBuriedFloorTallCore (2*a+7) (2*p+19) ((2*q+55)::R)
    ((.O,1)::(.W,2*b+8)::(.Z,0)::(.W,0)::T)
    (clockBudgetMono (by decide : 4≤12) U BU) H
  change MacroAt (n+K) ⟨.mBR,(.O,1)::(.W,2*a+8)::(.O,1)::(.W,2*b+8)::
    (.Z,0)::(.W,0)::T,dTwoBuriedCoreOutput (clockSweep 4 U)⟩ at A1
  rw [F1] at A1
  have A2 := bH452NormalizeTallSeven a b (p+4) ((.Z,0)::(.W,0)::T)
    (corePack ((2*q+39)::clockSweep 64 R)) (by
      simpa only [V,dTwoBuriedCoreOutput,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using A1)
  have A3 := bBuriedFloorTallCore (2*a+6) (2*p+15) ((2*q+39)::clockSweep 64 R)
    ((.Z,0)::(.W,2*b+8)::(.Z,0)::(.W,0)::T)
    (clockBudgetMono (by decide : 4≤8) V B1) (by
      simpa only [oddRelayFeed,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using A2)
  change MacroAt (n+K+7+coreCount (((2*q+39)::clockSweep 64 R).length))
    ⟨.mBR,(.O,1)::(.W,2*a+7)::(.Z,0)::(.W,2*b+8)::(.Z,0)::(.W,0)::T,
      dTwoBuriedCoreOutput (clockSweep 4 V)⟩ at A3
  rw [F2] at A3
  have A4 := bH452NormalizeTallTwentyFive a b (p+2) T
    (corePack ((2*q+23)::clockSweep 128 R)) (by
      simpa only [X,dTwoBuriedCoreOutput,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using A3)
  have A5 := bBuriedFloorTallCore (2*a+5) (2*p+11) ((2*q+23)::clockSweep 128 R)
    ((.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T) B2 (by
      simpa only [oddRelayFeed,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using A4)
  simp only [←Nat.add_assoc] at A5
  change MacroAt (n+K+7+coreCount (((2*q+39)::clockSweep 64 R).length)+25+
    coreCount (((2*q+23)::clockSweep 128 R).length))
    ⟨.mBR,(.O,1)::(.W,2*a+6)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,
      dTwoBuriedCoreOutput (clockSweep 4 X)⟩ at A5
  rw [F3] at A5
  have A6 := bH452NormalizeTallFourteen a b p q ((.Z,0)::(.W,0)::T)
    (corePack (clockSweep 192 R)) (by
      simpa only [Y,dTwoBuriedCoreOutput,corePack] using A5)
  simp only [List.length_cons,clockSweep_length] at A6
  have E : n+K+7+K+25+K+14=n+3*K+46 := by omega
  rw [E] at A6
  exact A6
#print axioms bH452NormalizeThreeTall
end
section
set_option linter.unusedSimpArgs false
def h452NormalizeTallFrame (a b : Nat) (T : List (TokL × Nat)) :=
  (.O,2)::(.W,2*a+9)::(.O,1)::(.W,2*b+8)::(.Z,0)::(.W,0)::T

def h452NormalizeTallDeposit (b : Nat) (T : List (TokL × Nat)) :=
  (.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T

theorem bH452NormalizeTallAdvance {n : Nat} (a b p q : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (HA : 1≤a) (HP : 21≤p) (HQ : 55≤q)
    (P : p%2=1) (Q : q%2=1) (NR : R≠[]) (B : ClockBudget 12 (p::q::R))
    (H : MacroAt n ⟨.mBR,h452NormalizeTallFrame a b T,oddRelayFeed (p::q::R)⟩) :
    MacroAt (n+3*coreCount (R.length+1)+46)
      ⟨.mBR,h452NormalizeTallFrame ((p-21)/2) (a-1) (h452NormalizeTallDeposit b T),
        oddRelayFeed (clockSweep 48 (q::R))⟩ := by
  let x := (p-19)/2
  let y := (q-55)/2
  have E : 2*x+19=p := by dsimp [x]; omega
  have F : 2*y+55=q := by dsimp [y]; omega
  have AD : 2*((p-21)/2)+9=2*x+7 := by dsimp [x]; omega
  have BD : 2*(a-1)+8=2*a+6 := by omega
  have RD : q-48=2*y+7 := by omega
  have S : clockSweep 48 (q::R)=(q-48)::clockSweep 192 R := by
    cases R with
    | nil => exact (NR rfl).elim
    | cons h R => rfl
  have C := bH452NormalizeThreeTall a b x y R T NR (by simpa only [E,F] using B) (by
    simpa only [E,F,h452NormalizeTallFrame] using H)
  simpa only [h452NormalizeTallFrame,h452NormalizeTallDeposit,AD,BD,S,RD] using C

def h452NormalizeTallRunBudget : Nat → Nat → List Nat → Prop
  | 0,_,_ => True
  | k+1,a,p::q::R =>
      R≠[] ∧ 1≤a ∧ 21≤p ∧ 55≤q ∧ p%2=1 ∧ q%2=1 ∧ ClockBudget 12 (p::q::R) ∧
        h452NormalizeTallRunBudget k ((p-21)/2) (clockSweep 48 (q::R))
  | _+1,_,_ => False

def h452NormalizeTallRun : Nat → Nat → Nat → List Nat → List (TokL × Nat) →
    Nat × Nat × List Nat × List (TokL × Nat) × Nat
  | k+1,a,b,p::q::R,T =>
      let (x,y,V,U,t) := h452NormalizeTallRun k ((p-21)/2) (a-1)
        (clockSweep 48 (q::R)) (h452NormalizeTallDeposit b T)
      (x,y,V,U,3*coreCount (R.length+1)+46+t)
  | _,a,b,R,T => (a,b,R,T,0)

theorem bH452NormalizeTallRun {n : Nat} (k a b : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : h452NormalizeTallRunBudget k a R)
    (H : MacroAt n ⟨.mBR,h452NormalizeTallFrame a b T,oddRelayFeed R⟩) :
    let (a',b',V,U,t) := h452NormalizeTallRun k a b R T
    MacroAt (n+t) ⟨.mBR,h452NormalizeTallFrame a' b' U,oddRelayFeed V⟩ := by
  induction k generalizing n a b R T with
  | zero => exact H
  | succ k ih =>
    cases R with
    | nil => exact B.elim
    | cons p R =>
      cases R with
      | nil => exact B.elim
      | cons q R =>
        obtain ⟨NR,HA,HP,HQ,P,Q,CB,NX⟩ := B
        let V := clockSweep 48 (q::R)
        let U := h452NormalizeTallDeposit b T
        let s := 3*coreCount (R.length+1)+46
        have J := bH452NormalizeTallAdvance a b p q R T HA HP HQ P Q NR CB H
        have K := ih ((p-21)/2) (a-1) V U NX J
        cases E : h452NormalizeTallRun k ((p-21)/2) (a-1) V U with
        | mk x P =>
          rcases P with ⟨y,W,L,t⟩
          rw [E] at K
          change (let (u,v,L,W,t) := h452NormalizeTallRun k ((p-21)/2) (a-1) V U;
            MacroAt (n+(s+t)) _)
          rw [E]
          simpa only [s,Nat.add_assoc] using K

theorem h452NormalizeTallRunClock (k a b : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : h452NormalizeTallRunBudget k a R) :
    let (_,_,V,_,t) := h452NormalizeTallRun k a b R T
    V.length+k=R.length ∧ t+11*k+72*4^V.length=72*4^R.length := by
  induction k generalizing a b R T with
  | zero => simp [h452NormalizeTallRun]
  | succ k ih =>
    cases R with
    | nil => exact B.elim
    | cons p R =>
      cases R with
      | nil => exact B.elim
      | cons q R =>
        obtain ⟨NR,HA,HP,HQ,P,Q,CB,B⟩ := B
        let V := clockSweep 48 (q::R)
        let U := h452NormalizeTallDeposit b T
        have J := ih ((p-21)/2) (a-1) V U B
        cases E : h452NormalizeTallRun k ((p-21)/2) (a-1) V U with
        | mk x P =>
          rcases P with ⟨y,W,L,t⟩
          rw [E] at J
          obtain ⟨LL,TT⟩ := J
          have VL : V.length=R.length+1 := by simp [V]
          rw [VL] at LL TT
          have K := coreCount_formula (R.length+1)
          have K' : (4:Nat)^((p::q::R).length)=4^(R.length+1)*4 := by
            simp only [List.length_cons,Nat.pow_succ]
          change (let (_,_,L,_,t) := h452NormalizeTallRun k ((p-21)/2) (a-1) V U;
            L.length+(k+1)=(p::q::R).length ∧
              (3*coreCount (R.length+1)+46+t)+11*(k+1)+72*4^L.length=72*4^((p::q::R).length))
          rw [E,K']
          simp only [List.length_cons]
          exact ⟨by omega,by omega⟩
#print axioms bH452NormalizeTallAdvance
#print axioms bH452NormalizeTallRun
#print axioms h452NormalizeTallRunClock
end
end BB6.H452
