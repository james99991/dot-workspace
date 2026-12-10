import H452W10LiteralExit
import H452TripleWarmRelay
import ShallowD2Core

namespace BB6.H452
set_option maxHeartbeats 1500000
private theorem clockBudgetFirstNine {R : List Nat} (B : ClockBudget 16 R) :
    ClockBudget 4 (9::R) := by
  cases R with
  | nil => exact False.elim B
  | cons w R => exact ⟨by decide,by decide,B⟩

private theorem clockBudgetFirstFive {R : List Nat} (B : ClockBudget 16 R) :
    ClockBudget 4 (5::R) := by
  cases R with
  | nil => exact False.elim B
  | cons w R => exact ⟨by decide,by decide,B⟩

private theorem sweepNine {R : List Nat} (N : R≠[]) :
    clockSweep 4 (9::R)=5::clockSweep 16 R := by
  cases R with
  | nil => exact (N rfl).elim
  | cons _ _ => rfl

private theorem sweepFive {R : List Nat} (N : R≠[]) :
    clockSweep 4 (5::R)=1::clockSweep 16 R := by
  cases R with
  | nil => exact (N rfl).elim
  | cons _ _ => rfl

private theorem budgetNonempty (q : Nat) (R : List Nat) (B : ClockBudget q R) : R≠[] := by
  intro E
  subst R
  exact B

/-- The nonterminal floor is exact for paying both aligned tall cores.
This does not say that an underfunded tape halts. -/
theorem h452W10PairBudget (R : List Nat) :
    (ClockBudget 16 R ∧ ClockBudget 16 (clockSweep 16 R)) ↔ ClockBudget 32 R := by
  have E := dTwoClockBudgetSweepIff 16 16 R (by decide)
  exact ⟨fun h => E.mp h.2, fun h => ⟨clockBudgetMono (by decide : 16≤32) R h,E.mpr h⟩⟩

/-- Two tall B cores and 46 literals replace the exposed physical W10.
The remaining old rail never changes its width other than the two debit sweeps. -/
theorem h452W10Exit {n : Nat} (a b c : Nat)
    (L : List (TokL × Nat)) (S : List Nat) (B : ClockBudget 128 S)
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::L,oddRelayFeed (9::(2*c+33)::S)⟩) :
    MacroAt (n+2*coreCount (S.length+1)+46)
      ⟨.mBR,(.O,2)::(.W,2*c+1)::(.O,1)::(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+1)::L,
        oddRelayFeed (clockSweep 128 S)⟩ := by
  let R := (2*c+33)::S
  let k := coreCount (S.length+1)
  have NS := budgetNonempty 128 S B
  have E : ClockBudget 32 R := by
    cases S with
    | nil => exact (NS rfl).elim
    | cons h S => change (2*c+33)%2=1 ∧ 33≤2*c+33 ∧ ClockBudget 128 (h::S)
                  exact ⟨by omega,by omega,B⟩
  have E1 := clockBudgetMono (by decide : 16≤32) R E
  have A1 := bBuriedFloorTallCore (2*a+1) 9 R ((.O,1)::(.W,2*b+3)::L)
    (clockBudgetFirstNine E1) H
  rw [sweepNine (budgetNonempty 16 R E1)] at A1
  have M1 : MacroAt (n+k)
      ⟨.mBR,(.O,1)::(.W,2*(a+1))::(.O,1)::(.W,2*b+3)::L,
        (.W,6)::corePack (clockSweep 16 R)⟩ := by
    simpa [k,R,dTwoBuriedCoreOutput,Nat.mul_add,Nat.add_assoc] using A1
  have M2 := h452TripleWarmRelay (a+1) 2 (2*b+3) L (corePack (clockSweep 16 R)) M1
  have Y : MacroAt (n+k+7)
      ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,0)::(.W,2*b+3)::L,
        oddRelayFeed (5::clockSweep 16 R)⟩ := by
    simpa [oddRelayFeed,Nat.mul_add,Nat.add_assoc] using M2
  have E2 := clockBudgetSweep 16 16 R (by decide) E
  have A2 := bBuriedFloorTallCore (2*a) 5 (clockSweep 16 R) ((.Z,0)::(.W,2*b+3)::L)
    (clockBudgetFirstFive E2) Y
  rw [sweepFive (budgetNonempty 16 _ E2),clockSweep_length,clockSweep_add] at A2
  have S2 : clockSweep 32 R=(2*c+1)::clockSweep 128 S := by
    cases S with
    | nil => exact (NS rfl).elim
    | cons _ _ =>
      change (2*c+33-32)::clockSweep 128 _ = _
      rw [show 2*c+33-32=2*c+1 by omega]
  rw [S2] at A2
  have U : clockSweep 128 S≠[] := budgetNonempty 0 _ (clockBudgetSweep 128 0 S (by decide) B)
  cases W : clockSweep 128 S with
  | nil => exact (U W).elim
  | cons w T =>
    rw [W] at A2
    have Q : MacroAt (n+k+7+k)
        ⟨.mBR,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,2*b+3)::L,
          (.W,2)::(.O,1)::(.W,2*c+1)::(.O,1)::(.W,w)::corePack T⟩ := by
      simpa [k,R,dTwoBuriedCoreOutput,corePack] using A2
    have T2 := h452W10LiteralExit a b c L ((.W,w)::corePack T) Q
    have clockEq : n+k+7+k+39=n+2*k+46 := by omega
    rw [clockEq] at T2
    exact T2

theorem h452W10ExitClock (k : Nat) : 2*coreCount (k+1)+46 = 36*4^(k+2)+8 := by
  have H := coreCount_formula (k+1)
  have E : (4:Nat)^(k+2)=4^(k+1)*4 := by rw [Nat.pow_succ]
  rw [E]
  omega

#print axioms h452W10Exit
#print axioms h452W10ExitClock
end BB6.H452
