import H452LateTripleAlignmentLiteral
import ShallowD2Core
namespace BB6.H452
set_option maxHeartbeats 1500000

private theorem alignmentEvenHead (R : List Nat) (N : R≠[]) (B : ClockBudget 0 R) :
    ∃ q S, R=(2*q+1)::S := by
  cases R with
  | nil => exact (N rfl).elim
  | cons h R =>
    have H : h%2=1 := by cases R with
      | nil => exact B
      | cons k R => exact B.1
    exact ⟨h/2,R,congrArg (fun x => x::R) (by omega)⟩

/-- Exact guarded alignment before the 49-call family. A single
tall core is followed by 14 original stack steps, even if a
synthetic tape happens to offer another acceleration partway. -/
theorem h452LateTripleAlignment15 {n : Nat} (a p : Nat)
    (L : List (TokL × Nat)) (R : List Nat)
    (N : R≠[]) (B : ClockBudget 16 R)
    (H0 : MacroAt n
      ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,0)::L,oddRelayFeed ((2*p+5)::R)⟩) :
    MacroAt (n+coreCount R.length+14)
      ⟨.mBR,(.O,2)::(.W,2*p+1)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::L,
        oddRelayFeed (clockSweep 16 R)⟩ := by
  let V := clockSweep 16 R
  have B0 : ClockBudget 4 ((2*p+5)::R) := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R => exact ⟨by omega,by omega,B⟩
  have S : clockSweep 4 ((2*p+5)::R)=(2*p+1)::V := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R =>
      change (2*p+5-4)::clockSweep 16 (h::R)=(2*p+1)::clockSweep 16 (h::R)
      rw [show 2*p+5-4=2*p+1 by omega]
  have C := bBuriedFloorTallCore (2*a+1) (2*p+5) R ((.O,1)::(.W,0)::L) B0 H0
  rw [S] at C
  have NV : V≠[] := by
    intro I
    have H : V.length=R.length := clockSweep_length 16 R
    rw [I] at H
    exact N (List.eq_nil_of_length_eq_zero H.symm)
  obtain ⟨q,T,E⟩ := alignmentEvenHead V NV (clockBudgetSweep 16 0 R (by decide) B)
  rw [E] at C
  change MacroAt (n+coreCount R.length+14)
    ⟨.mBR,(.O,2)::(.W,2*p+1)::(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::L,oddRelayFeed V⟩
  rw [E]
  exact h452LateTripleAlignmentLiteral a p q L (corePack T) C

#print axioms h452LateTripleAlignment15
end BB6.H452
