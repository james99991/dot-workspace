import H452LateCanonicalSixty
import H452LateTripleAlignment
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- Composition of the two guarded junctions, with one prepayment
on the surviving old tail. The input is the narrow sweep exit,
and the output is the 49-call triple-tall frame. -/
theorem h452LateCanonicalTripleEntry75 {n : Nat} (a b p : Nat) (R : List Nat)
    (N : R≠[]) (B : ClockBudget 176 R) (A : 5≤a) (D : 1≤b) (P : 8≤p)
    (H : MacroAt n
      ⟨.mBR,[(.O,2),(.W,2*a+8),(.Z,0),(.W,2*b+3),(.O,0),(.W,0),(.O,1)],
        oddRelayFeed ((2*p+29)::R)⟩) :
    MacroAt (n+792*4^R.length+1)
      ⟨.mBR,[(.O,2),(.W,2*(a-2)+1),(.O,1),(.W,2*b),(.Z,0),(.W,0),(.Z,0),(.O,0)],
        oddRelayFeed ((2*p-15)::clockSweep 176 R)⟩ := by
  let V := clockSweep 112 R
  let Q := (2*p+1)::V
  have NV : V≠[] := by
    intro I
    have H : V.length=R.length := clockSweep_length 112 R
    rw [I] at H
    exact N (List.eq_nil_of_length_eq_zero H.symm)
  have BV : ClockBudget 64 V := clockBudgetSweep 112 64 R (by decide) B
  have BQ : ClockBudget 16 Q := by
    change ClockBudget 16 ((2*p+1)::V)
    cases E : V with
    | nil => exact (NV E).elim
    | cons h R => exact ⟨by omega,by omega,E ▸ BV⟩
  have S := h452LateCanonicalSixty a b p R N (clockBudgetMono (by decide : 112≤176) R B) H
  have X : 2*(b-1)+3=2*b+1 := by omega
  have Y : 2*(a-2)+5=2*a+1 := by omega
  have Z : 2*(b-1)+2=2*b := by omega
  have T := h452LateTripleAlignment15 (b-1) (a-2) [(.Z,0),(.O,0)] Q
    (by simp [Q]) BQ (by simpa only [X,Y,Q,V] using S)
  have E : clockSweep 16 Q=(2*p-15)::clockSweep 176 R := by
    change clockSweep 16 ((2*p+1)::V)=_
    cases K : V with
    | nil => exact (NV K).elim
    | cons h R' =>
      have F : clockSweep 64 (h::R')=clockSweep 176 R := by
        rw [←K]
        exact clockSweep_add 112 64 R
      change (2*p+1-16)::clockSweep 64 (h::R')=_
      rw [F,show 2*p+1-16=2*p-15 by omega]
  have Len : Q.length=R.length+1 := by simp [Q,V,clockSweep_length]
  have F := coreCount_formula (R.length+1)
  rw [Nat.pow_succ] at F
  have G : n+504*4^R.length+6+coreCount (R.length+1)+14=n+792*4^R.length+1 := by omega
  rw [E,Len,Z,G] at T
  exact T

#print axioms h452LateCanonicalTripleEntry75
end BB6.H452
