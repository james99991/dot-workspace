import StripOutputReserve
namespace BB6.H452
set_option maxHeartbeats 1500000
section
macro "h452_normal_literal" : tactic =>
  `(tactic| first
      | core_step
      | (simp [stepMacro,pushOL,pushWL,pushZ1L,pushZL,pushOR,pushZ1R,pushWR,
          push01PairsR,repZOR,tailOL,tailWL,tailZL,tailOR,tailZR,tailWR,
          Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> first
            | omega
            | (split <;> simp only [List.cons.injEq,Prod.mk.injEq,and_true,true_and,Nat.reduceAdd] <;> omega)))
theorem bH452NormalizeThinAvoid27 {n : Nat} (a b p q r u c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+8)::(.O,0)::(.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T,(.W,2*p+8)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩) :
    MacroAt (n+27) ⟨.mBR,(.O,2)::(.W,2*q+7)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+8)::(.O,0)::(.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T,(.O,2)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H0 (by h452_normal_literal)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+8)::(.O,0)::(.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T,(.W,0)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H1 (by h452_normal_literal)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T,(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H2 (by h452_normal_literal)
  have H4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*c+7)::T,(.W,2*b+8)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H3 (by h452_normal_literal)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*c+7)::T,(.O,0)::(.W,2*b+8)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H4 (by h452_normal_literal)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*c+7)::T,(.Z,0)::(.W,2*b+8)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H5 (by h452_normal_literal)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.W,2*b+8)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H6 (by h452_normal_literal)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*c+6)::T,(.W,2*b+8)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H7 (by h452_normal_literal)
  have H9 : MacroAt (n+9) ⟨.mBR,(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H8 (by h452_normal_literal)
  have H10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.W,2*a+9)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H9 (by h452_normal_literal)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*a+9)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H10 (by h452_normal_literal)
  have H12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*a+9)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.Z,0)::(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H11 (by h452_normal_literal)
  have H13 : MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H12 (by h452_normal_literal)
  have H14 : MacroAt (n+14) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H13 (by h452_normal_literal)
  have H15 : MacroAt (n+15) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.Z,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H14 (by h452_normal_literal)
  have H16 : MacroAt (n+16) ⟨.mBR,(.O,3)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H15 (by h452_normal_literal)
  have H17 : MacroAt (n+17) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.W,2*p+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H16 (by h452_normal_literal)
  have H18 : MacroAt (n+18) ⟨.mAR,(.O,0)::(.W,2*p+8)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H17 (by h452_normal_literal)
  have H19 : MacroAt (n+19) ⟨.mFL,(.O,0)::(.W,2*p+8)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.Z,0)::(.O,0)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H18 (by h452_normal_literal)
  have H20 : MacroAt (n+20) ⟨.mBR,(.O,2)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H19 (by h452_normal_literal)
  have H21 : MacroAt (n+21) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H20 (by h452_normal_literal)
  have H22 : MacroAt (n+22) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.Z,0)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H21 (by h452_normal_literal)
  have H23 : MacroAt (n+23) ⟨.mBR,(.O,3)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,0)::(.Z,0)::(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H22 (by h452_normal_literal)
  have H24 : MacroAt (n+24) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.W,2*q+7)::(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H23 (by h452_normal_literal)
  have H25 : MacroAt (n+25) ⟨.mAR,(.O,0)::(.W,2*q+8)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.O,1)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H24 (by h452_normal_literal)
  have H26 : MacroAt (n+26) ⟨.mFL,(.O,0)::(.W,2*q+8)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::(.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,(.Z,0)::(.O,0)::(.W,2*r+7)::(.O,1)::(.W,2*u+7)::R⟩ := .next H25 (by h452_normal_literal)
  exact .next H26 (by h452_normal_literal)

#print axioms bH452NormalizeThinAvoid27

end
section
/-- The incomplete normalization pair does not need its failed tall guard.
After the short core, a different literal relay consumes the first
two right words and exposes the next ordinary tall entrance. -/
theorem bH452NormalizeShortThroughThin27 {n : Nat} (a b p q r u c : Nat)
    (T : List (TokL × Nat)) (R : List Nat) (N : R≠[])
    (B : ClockBudget 2 ((2*p+9)::(2*q+15)::(2*r+39)::(2*u+135)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a+7)::(.O,0)::
          (.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T,
        oddRelayFeed ((2*p+9)::(2*q+15)::(2*r+39)::(2*u+135)::R)⟩) :
    MacroAt (n+shortCount (R.length+3)+27)
      ⟨.mBR,(.O,2)::(.W,2*q+7)::(.O,1)::(.W,2*p+7)::(.O,1)::(.W,2*a+8)::
          (.Z,0)::(.W,2*b+9)::(.O,0)::(.W,2*c+6)::T,
        oddRelayFeed ((2*r+7)::(2*u+7)::clockSweep 512 R)⟩ := by
  let L : List (TokL × Nat) := (.O,0)::(.W,2*b+8)::(.Z,1)::(.W,2*c+7)::T
  let V := (2*q+15)::(2*r+39)::(2*u+135)::R
  let U := (2*p+9)::V
  have C := bBuriedFloorShortCore (2*a+7) (2*p+9) V L B H
  have G : clockSweep 2 U=(2*p+7)::(2*q+7)::(2*r+7)::(2*u+7)::clockSweep 512 R := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R => simp only [U,V,clockSweep,Nat.reduceMul,List.cons.injEq,and_true,true_and] <;> omega
  change MacroAt (n+shortCount V.length)
    ⟨.mBR,(.O,1)::(.W,2*a+8)::L,dTwoBuriedCoreOutput (clockSweep 2 U)⟩ at C
  rw [G] at C
  have F := bH452NormalizeThinAvoid27 a b p q r u c T (corePack (clockSweep 512 R)) (by
    simpa only [L,dTwoBuriedCoreOutput,corePack] using C)
  simpa only [V,List.length_cons,Nat.add_assoc,oddRelayFeed,corePack] using F
#print axioms bH452NormalizeShortThroughThin27
end

end BB6.H452
