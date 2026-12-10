import H452PostW10ReturnLiteral
import ShallowD2Core
namespace BB6.H452
set_option maxHeartbeats 1500000

private theorem postW10ReturnSweep (p : Nat) (R : List Nat)
    (N : R≠[]) :
    clockSweep 4 ((p+4)::R)=p::clockSweep 16 R := by
  cases R with
  | nil => exact (N rfl).elim
  | cons h R => simp [clockSweep]

private theorem postW10ReturnBudget (p : Nat) (R : List Nat)
    (N : R≠[]) (P : 5≤p) (O : p%2=1) (B : ClockBudget 16 R) :
    ClockBudget 4 (p::R) := by
  cases R with
  | nil => exact (N rfl).elim
  | cons h R => exact ⟨O,P,B⟩

/-- The shared 79-dispatch B-to-A connector. The three tall calls
share the same old bank and each charges 16 on its deep suffix. -/
theorem h452PostW10TransferToReverse {n : Nat} (a p : Nat) (R : List Nat)
    (N : R≠[]) (B : ClockBudget 48 R)
    (H0 : MacroAt n
      ⟨.mBR,[(.O,1),(.W,2*a+6),(.O,0),(.W,0),(.O,1)],(.W,2*p+14)::corePack R⟩) :
    MacroAt (n+216*4^R.length+19)
      ⟨.mAR,[(.O,0),(.W,0),(.O,1)],
        (.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::corePack (clockSweep 48 R)⟩ := by
  let S := clockSweep 16 R
  let T := clockSweep 16 S
  let U := clockSweep 16 T
  have NS : S≠[] := by
    intro I
    have H := clockSweep_length 16 R
    change S.length=R.length at H
    rw [I] at H
    exact N (List.eq_nil_of_length_eq_zero H.symm)
  have NT : T≠[] := by
    intro I
    have H := clockSweep_length 16 S
    change T.length=S.length at H
    rw [I] at H
    exact NS (List.eq_nil_of_length_eq_zero H.symm)
  have B32 : ClockBudget 32 S := clockBudgetSweep 16 32 R (by decide) B
  have B16 : ClockBudget 16 T := clockBudgetSweep 16 16 S (by decide) B32
  have B0 : ClockBudget 4 ((2*p+13)::R) :=
    postW10ReturnBudget _ R N (by omega) (by omega) (clockBudgetMono (by decide : 16≤48) R B)
  have B1 : ClockBudget 4 ((2*p+9)::S) :=
    postW10ReturnBudget _ S NS (by omega) (by omega) (clockBudgetMono (by decide : 16≤32) S B32)
  have B2 : ClockBudget 4 ((2*p+5)::T) := postW10ReturnBudget _ T NT (by omega) (by omega) B16
  have H1 := h452PostW10ReturnLiteral0 a p (corePack R) H0
  have H2 := bBuriedFloorTallCore (2*a+4) (2*p+13) R [(.Z,0),(.W,0)] B0 H1
  rw [postW10ReturnSweep (2*p+9) R N] at H2
  have H3 := h452PostW10ReturnLiteral1 a p (corePack S) H2
  have H4 := bBuriedFloorTallCore (2*a+3) (2*p+9) S [(.O,1),(.W,0),(.Z,0),(.O,0)] B1 H3
  rw [postW10ReturnSweep (2*p+5) S NS] at H4
  have H5 := h452PostW10ReturnLiteral2 a p (corePack T) H4
  have H6 := bBuriedFloorTallCore (2*a+2) (2*p+5) T [(.Z,0),(.W,0),(.Z,0),(.O,0)] B2 H5
  rw [postW10ReturnSweep (2*p+1) T NT] at H6
  have H7 := h452PostW10ReturnLiteral3 a p (corePack U) H6
  have SL : S.length=R.length := clockSweep_length 16 R
  have TL : T.length=R.length := (clockSweep_length 16 S).trans SL
  rw [SL,TL] at H7
  have C := coreCount_formula R.length
  have D : n+10+coreCount R.length+29+coreCount R.length+7+coreCount R.length+30 =
      n+216*4^R.length+19 := by omega
  have F : U=clockSweep 48 R := by
    change clockSweep 16 (clockSweep 16 (clockSweep 16 R))=_
    rw [clockSweep_add,clockSweep_add]
  rwa [D,F] at H7

#print axioms h452PostW10TransferToReverse
end BB6.H452
