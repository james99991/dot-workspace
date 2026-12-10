import H452LateCanonicalSixtyLiteral
import ShallowD2Core
namespace BB6.H452
set_option maxHeartbeats 1500000

private theorem sixtyPairBudget (f x y : Nat) (R : List Nat) (N : R≠[])
    (A : x%2=1) (B : f+1≤x) (C : y%2=1) (D : 4*f+1≤y) (T : ClockBudget (16*f) R) :
    ClockBudget f (x::y::R) := by
  cases R with
  | nil => exact (N rfl).elim
  | cons h R => exact ⟨A,B,C,D,by simpa only [show 4*(4*f)=16*f by omega] using T⟩

private theorem sixtyPairSweep (f x y : Nat) (R : List Nat) (N : R≠[]) :
    clockSweep f (x::y::R)=(x-f)::(y-4*f)::clockSweep (16*f) R := by
  cases R with
  | nil => exact (N rfl).elim
  | cons h R => simp only [clockSweep,show 4*(4*f)=16*f by omega]

/-- End of the second canonical sweep: one more tall core than
the ordinary block. The held right suffix pays 112 geometric
units while the two exposed heads remain explicit. -/
theorem h452LateCanonicalSixty {n : Nat} (a b p : Nat) (R : List Nat)
    (N : R≠[]) (B : ClockBudget 112 R)
    (H0 : MacroAt n
      ⟨.mBR,[(.O,2),(.W,2*a+8),(.Z,0),(.W,2*b+3),(.O,0),(.W,0),(.O,1)],
        oddRelayFeed ((2*p+29)::R)⟩) :
    MacroAt (n+504*4^R.length+6)
      ⟨.mBR,[(.O,2),(.W,2*b+1),(.O,1),(.W,0),(.Z,0),(.O,0)],
        oddRelayFeed ((2*a+1)::(2*p+1)::clockSweep 112 R)⟩ := by
  let V := fun k => clockSweep k R
  have NV (k : Nat) : V k≠[] := by
    intro I
    have H := clockSweep_length k R
    change (V k).length=R.length at H
    rw [I] at H
    exact N (List.eq_nil_of_length_eq_zero H.symm)
  have BV (k j : Nat) (H : k+j≤112) (E : k%2=0) :
      ClockBudget j (V k) := clockBudgetSweep k j R E (clockBudgetMono H R B)
  have B0 : ClockBudget 4 ((2*p+29)::R) := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R => exact ⟨by omega,by omega,clockBudgetMono (by decide : 16≤112) _ B⟩
  have S0 : clockSweep 4 ((2*p+29)::R)=(2*p+25)::V 16 := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R =>
      change (2*p+29-4)::clockSweep 16 (h::R)=(2*p+25)::clockSweep 16 (h::R)
      rw [show 2*p+29-4=2*p+25 by omega]
  have H1 := bBuriedFloorTallCore (2*a+6) (2*p+29) R
    [(.Z,0),(.W,2*b+3),(.O,0),(.W,0),(.O,1)] B0 H0
  rw [S0] at H1
  have H2 := h452LateCanonicalSixtyLit0 a b p (corePack (V 16)) H1
  have B1 := sixtyPairBudget 2 (2*a+7) (2*p+25) (V 16) (NV 16)
    (by omega) (by omega) (by omega) (by omega) (BV 16 32 (by decide) (by decide))
  have H3 := bBuriedFloorShortCore (2*b+1) (2*a+7) ((2*p+25)::V 16)
    [(.O,0),(.W,0),(.O,1)] B1 H2
  rw [sixtyPairSweep 2 (2*a+7) (2*p+25) (V 16) (NV 16)] at H3
  have E1 : clockSweep 32 (V 16)=V 48 := clockSweep_add 16 32 R
  rw [show 16*2=32 by decide,E1,show 2*a+7-2=2*a+5 by omega,show 2*p+25-4*2=2*p+17 by omega] at H3
  have H4 := h452LateCanonicalSixtyLit1 a b p (corePack (V 48)) H3
  have B2 := sixtyPairBudget 4 (2*a+5) (2*p+17) (V 48) (NV 48)
    (by omega) (by omega) (by omega) (by omega) (BV 48 64 (by decide) (by decide))
  have H5 := bBuriedFloorTallCore (2*b) (2*a+5) ((2*p+17)::V 48)
    [(.Z,0),(.W,0)] B2 H4
  rw [sixtyPairSweep 4 (2*a+5) (2*p+17) (V 48) (NV 48)] at H5
  have E2 : clockSweep 64 (V 48)=V 112 := clockSweep_add 48 64 R
  rw [show 16*4=64 by decide,E2,show 2*a+5-4=2*a+1 by omega,show 2*p+17-4*4=2*p+1 by omega] at H5
  have H6 := h452LateCanonicalSixtyLit2 a b p (corePack (V 112)) H5
  have LV (k : Nat) : (V k).length=R.length := clockSweep_length k R
  simp only [List.length_cons,LV] at H6
  have E := coreCount_formula R.length
  have F := coreCount_formula (R.length+1)
  have G := shortCount_formula (R.length+1)
  rw [Nat.pow_succ] at F G
  have D : n+coreCount R.length+18+shortCount (R.length+1)+10+coreCount (R.length+1)+29 =
      n+504*4^R.length+6 := by omega
  rw [D] at H6
  exact H6

#print axioms h452LateCanonicalSixty
end BB6.H452
