import H452CanonicalTailParametric
import H452FirstPayerParametric
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- At the measured canonical exit, the next 135 calls are safe with 220
units in the original coordinates. The deep bank moves two indices away
and pays a uniform debit in those original coordinates. -/
theorem h452CanonicalThroughTwoFailures {n : Nat} (R : List Nat)
    (B : ClockBudget 3604480 R)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,9370833404)::(.Z,0)::(.W,418867637)::(.O,0)::(.W,7149324)::(.Z,1)::(.W,1)::(.O,1)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,16821225615)::(.O,1)::(.W,165993789231)::(.O,1)::(.W,7061928713)::(.O,1)::(.W,88362006893)::(.O,1)::(.W,593950946045)::(.O,1)::(.W,3337861208381)::(.O,1)::(.W,17199720280637)::corePack R⟩) :
    MacroAt (n+(3960*4^(R.length+6)-13)) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,7149320)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,418867623)::(.O,1)::(.W,9370833349)::(.O,1)::(.W,16821225395)::(.O,1)::(.W,165993788351)::(.O,1)::(.W,7061925193)::(.O,1)::(.W,88361992813)::(.O,1)::(.W,593950889725)::(.O,1)::(.W,3337860983101)::(.O,1)::(.W,17199719379517)::corePack (clockSweep 3604480 R)⟩ := by
  let P := [3337861015869,17199719510589]
  let S := P++clockSweep 3080192 R
  have NR : R≠[] := by intro I; subst R; exact B
  have B0 : ClockBudget 3080192 R := clockBudgetMono (by decide) R B
  have H0 := h452CanonicalTail101 R B0 H
  have B1 : ClockBudget 32768 S := by
    apply (dTwoFloorCoreBudgetPullback 3080192 32768 P R NR (by decide)).2
    exact ⟨by simp [P,dTwoFloorDepositBudget],B⟩
  have H1 := h452FirstPayerRepairConnector S B1 (by simpa only [S,P,corePack,
    List.cons_append,List.nil_append] using H0)
  have NS : clockSweep 3080192 R≠[] := by
    intro I
    have L := clockSweep_length 3080192 R
    rw [I] at L
    exact NR (List.length_eq_zero_iff.mp L.symm)
  have ES : clockSweep 32768 S =
      [3337860983101,17199719379517]++clockSweep 3604480 R := by
    unfold S
    rw [dTwoFloorSweepPrefix _ _ _ NS,clockSweep_add]
    rfl
  have LS : S.length=R.length+2 := by simp [S,P,clockSweep_length]
  rw [ES,LS] at H1
  have C := coreCount_formula (R.length+7)
  have I : 4^(R.length+7)=4^(R.length+6)*4 := by exact Nat.pow_succ 4 (R.length+6)
  rw [I] at C
  have F : n+(3384*4^(R.length+6)-7)+2*coreCount (R.length+2+5)+32 =
      n+(3960*4^(R.length+6)-13) := by
    have L : R.length+2+5=R.length+7 := by omega
    rw [L]
    omega
  rw [F] at H1
  simpa only [corePack,List.cons_append,List.nil_append] using H1

/-- The measured entry and exit deep guards ask for the same original
budget, 252 units. The shallow guards are checked independently. -/
theorem h452CanonicalDeepFailureIff (R : List Nat) :
    (ClockBudget 1048576 (clockSweep 3080192 R) ↔ ClockBudget 4128768 R) ∧
    (ClockBudget 524288 (clockSweep 3604480 R) ↔ ClockBudget 4128768 R) := by
  exact ⟨dTwoClockBudgetSweepIff 3080192 1048576 R (by decide),
    dTwoClockBudgetSweepIff 3604480 524288 R (by decide)⟩

#print axioms h452CanonicalThroughTwoFailures
#print axioms h452CanonicalDeepFailureIff
end BB6.H452
