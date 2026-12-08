section
/-- Uniform right encoding at the output of either paid B core. -/
def dTwoBuriedCoreOutput : List Nat → List (TokR × Nat)
  | [] => []
  | c::R => (.W,c+1)::corePack R

theorem bBuriedFloorTallCore {n : Nat} (a p : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (B : ClockBudget 4 (p::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (p::R)⟩) :
    MacroAt (n+coreCount R.length)
      ⟨.mBR,(.O,1)::(.W,a+1)::T,dTwoBuriedCoreOutput (clockSweep 4 (p::R))⟩ := by
  obtain ⟨z,S,E,P⟩ := corePlanOfBudget p R B
  rw [E]
  exact (P.runWithNoEThree a n T H).1

theorem bBuriedFloorShortCore {n : Nat} (a p : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (B : ClockBudget 2 (p::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,oddRelayFeed (p::R)⟩) :
    MacroAt (n+shortCount R.length)
      ⟨.mBR,(.O,1)::(.W,a+1)::T,dTwoBuriedCoreOutput (clockSweep 2 (p::R))⟩ := by
  obtain ⟨z,S,E,P⟩ := shortCorePlanOfBudget p R B
  rw [E]
  exact (P.run a n T H).1

/-- The first tall core and seven-macro split advance an arbitrary
right packet, pay exactly 4 reserve, and keep the number of rails. -/
theorem bBuriedFloorFirst {n : Nat} (a p : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (N : R≠[]) (B : ClockBudget 4 ((2*p+5)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+5)::(.O,1)::(.W,1)::T,
      oddRelayFeed ((2*p+5)::R)⟩) :
    MacroAt (n+coreCount R.length+7)
      ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,1)::T,
        oddRelayFeed (clockSweep 4 ((2*p+5)::R))⟩ := by
  have E : clockSweep 4 ((2*p+5)::R)=(2*p+1)::clockSweep 16 R := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h U =>
      change (2*p+5-4)::clockSweep 16 (h::U)=(2*p+1)::clockSweep 16 (h::U)
      rw [show 2*p+5-4=2*p+1 by omega]
  have C := bBuriedFloorTallCore (2*a+3) (2*p+5) R ((.O,1)::(.W,1)::T) B (by
    simpa only [Nat.add_assoc] using H)
  rw [E] at C ⊢
  cases S : clockSweep 16 R with
  | nil =>
      have W := clockSweep_length 16 R
      rw [S] at W
      exact (N (List.length_eq_zero_iff.mp W.symm)).elim
  | cons h U =>
      have C' := bBuriedFloorLink0 a p T ((.W,h)::corePack U) (by simpa only [S,dTwoBuriedCoreOutput,corePack,show 2*a+3+1=2*a+4 by omega,show 2*p+1+1=2*p+2 by omega] using C)
      simpa only [oddRelayFeed,corePack,S] using C'

#print axioms bBuriedFloorTallCore
#print axioms bBuriedFloorShortCore
#print axioms bBuriedFloorFirst
end
section
/-- Joining the first two paid cores inserts one new leading deposit.
Old right rails pay 8 in total, before the next stage sees them. -/
theorem bBuriedFloorFirstTwo {n : Nat} (a b p : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (N : R≠[]) (B : ClockBudget 8 ((2*p+9)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+5)::(.O,1)::(.W,1)::(.O,1)::(.W,2*b+3)::T,
      oddRelayFeed ((2*p+9)::R)⟩) :
    MacroAt (n+coreCount R.length+7+coreCount R.length+18)
      ⟨.mBR,(.O,2)::(.W,2*b+5)::T,oddRelayFeed ((2*a+3)::clockSweep 8 ((2*p+9)::R))⟩ := by
  let L := (.O,1)::(.W,2*b+3)::T
  let S := clockSweep 16 R
  have E : clockSweep 4 ((2*p+9)::R)=(2*p+5)::S := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h U =>
      change (2*p+9-4)::clockSweep 16 (h::U)=(2*p+5)::clockSweep 16 (h::U)
      rw [show 2*p+9-4=2*p+5 by omega]
  have F : clockSweep 4 ((2*p+5)::S)=(2*p+1)::clockSweep 16 S := by
    have HN : S≠[] := by
      intro Z
      have W := clockSweep_length 16 R
      change S.length=R.length at W
      rw [Z] at W
      exact N (List.length_eq_zero_iff.mp W.symm)
    cases K : S with
    | nil => exact (HN K).elim
    | cons h U =>
      change (2*p+5-4)::clockSweep 16 (h::U)=(2*p+1)::clockSweep 16 (h::U)
      rw [show 2*p+5-4=2*p+1 by omega]
  have G : clockSweep 8 ((2*p+9)::R)=(2*p+1)::clockSweep 16 S := by
    rw [←clockSweep_add (4:Nat) 4,E,F]
  have E1 := bBuriedFloorFirst a (p+2) R L N
    (by simpa only [show 2*(p+2)+5=2*p+9 by omega] using clockBudgetMono (by decide : 4≤8) _ B)
    (by simpa only [show 2*(p+2)+5=2*p+9 by omega] using H)
  simp only [show 2*(p+2)+5=2*p+9 by omega,E] at E1
  have B1 := clockBudgetSweep 4 4 ((2*p+9)::R) (by decide) B
  rw [E] at B1
  have E2 := bBuriedFloorTallCore (2*a+2) (2*p+5) S ((.Z,0)::(.W,1)::L) B1 E1
  have TL : S.length=R.length := clockSweep_length _ _
  rw [F,TL] at E2
  rw [G]
  cases J : clockSweep 16 S with
  | nil =>
      have W := clockSweep_length 16 S
      rw [J,TL] at W
      exact (N (List.length_eq_zero_iff.mp W.symm)).elim
  | cons h U =>
      have E3 := bBuriedFloorLink1 a b p T ((.W,h)::corePack U) (by
        simpa only [L,J,dTwoBuriedCoreOutput,corePack,show 2*a+2+1=2*a+3 by omega,show 2*p+1+1=2*p+2 by omega] using E2)
      simpa only [oddRelayFeed,corePack,J] using E3

#print axioms bBuriedFloorFirstTwo
end
