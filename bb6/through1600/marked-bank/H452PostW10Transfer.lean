import H452PostW10TransferLiteral
import ShallowD2Core
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- Stored old widths after one late growing-block payment. The old
head pays the extra literal debit of one, including when terminal. -/
def postW10TransferOld (p : Nat) (R : List Nat) : List Nat :=
  match R with
  | [] => [2*p+13]
  | h::T => (2*p-11)::clockSweep 48 (h::T)

private theorem postW10TransferBudget (a p : Nat) (R : List Nat)
    (B : R≠[] → 6≤p ∧ ClockBudget 48 R) :
    ClockBudget 4 ((2*p+1)::R) ∧
      ∃ q, clockSweep 4 ((2*p+1)::R)=(2*q+5)::clockSweep 16 R ∧
        ClockBudget 2 ((2*a+3)::(2*q+5)::clockSweep 16 R) ∧
        clockSweep 2 ((2*a+3)::(2*q+5)::clockSweep 16 R) =
          (2*a+1)::postW10TransferOld p R := by
  cases R with
  | nil =>
    have H : ClockBudget 4 [2*p+1] := by change (2*p+1)%2=1; omega
    refine ⟨H,p,rfl,?_,rfl⟩
    change (2*a+3)%2=1 ∧ 3≤2*a+3 ∧ (2*p+5)%2=1
    omega
  | cons h R =>
    obtain ⟨M,B48⟩ := B (by simp)
    let X := clockSweep 16 (h::R)
    have B0 : ClockBudget 4 ((2*p+1)::h::R) := by
      exact ⟨by omega,by omega,clockBudgetMono (by decide : 16≤48) _ B48⟩
    have B32 : ClockBudget 32 X := clockBudgetSweep 16 32 _ (by decide) B48
    have Q : 2*(p-4)+5=2*p+1-4 := by omega
    refine ⟨B0,p-4,?_,?_,?_⟩
    · change (2*p+1-4)::X=(2*(p-4)+5)::X
      rw [Q]
    · cases W : X with
      | nil =>
        rw [W] at B32
        exact False.elim B32
      | cons w T =>
        change ClockBudget 2 ((2*a+3)::(2*(p-4)+5)::X)
        rw [W] at B32 ⊢
        exact ⟨by omega,by omega,by omega,by omega,B32⟩
    · have C : clockSweep 32 X=clockSweep 48 (h::R) := clockSweep_add 16 32 _
      cases W : X with
      | nil =>
        rw [W] at B32
        exact False.elim B32
      | cons w T =>
        change clockSweep 2 ((2*a+3)::(2*(p-4)+5)::X) =
          (2*a+1)::(2*p-11)::clockSweep 48 (h::R)
        rw [←C,W]
        change (2*a+3-2)::(2*(p-4)+5-8)::clockSweep 32 (w::T) = _
        rw [show 2*a+3-2=2*a+1 by omega,show 2*(p-4)+5-8=2*p-11 by omega]

/-- The later normalization frame is different from the earlier canonical
33-block, though both use the same two generic B cores. -/
theorem h452PostW10Transfer33 {n : Nat} (a b e p : Nat)
    (L : List (TokL × Nat)) (R : List Nat)
    (B : R≠[] → 6≤p ∧ ClockBudget 48 R)
    (H0 : MacroAt n
      ⟨.mBR,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*e+1)::L,(.W,2*p+2)::corePack R⟩) :
    MacroAt (n+coreCount R.length+shortCount (R.length+1)+31)
      ⟨.mBR,(.O,1)::(.W,2*b+2)::(.O,0)::(.W,2*e)::L,
        (.W,2*a+2)::corePack (postW10TransferOld p R)⟩ := by
  obtain ⟨B0,q,F1,B2,F2⟩ := postW10TransferBudget a p R B
  have H1 := h452PostW10TransferLiteralBeforeTall a b e p L (corePack R) H0
  have H2 := bBuriedFloorTallCore (2*a+2) (2*p+1) R ((.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*e)::L) B0 H1
  rw [F1] at H2
  have H3 := h452PostW10TransferLiteralBeforeShort a b e q L (corePack (clockSweep 16 R))
      (by simpa only [dTwoBuriedCoreOutput,Nat.add_assoc] using H2)
  have H4 := bBuriedFloorShortCore (2*b+1) (2*a+3) ((2*q+5)::clockSweep 16 R) ((.O,0)::(.W,2*e)::L) B2 H3
  rw [F2] at H4
  simp only [dTwoBuriedCoreOutput,List.length_cons,clockSweep_length] at H4
  have E : n+(13+coreCount R.length)+18+shortCount (R.length+1) =
      n+coreCount R.length+shortCount (R.length+1)+31 := by omega
  rw [E] at H4
  exact H4

theorem h452PostW10TransferClock (r : Nat) :
    coreCount r+shortCount (r+1)+31 = 216*4^r-1 := by
  have C := h452Normalize33OneTime r
  rw [Nat.pow_succ] at C
  omega

#print axioms h452PostW10Transfer33
#print axioms h452PostW10TransferClock
end BB6.H452
