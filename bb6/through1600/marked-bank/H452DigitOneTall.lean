import H452TripleWarmRelay
import H452DepositHeadAnyTail
import ShallowD2Core
namespace BB6.H452
set_option maxHeartbeats 1500000
private theorem oneTall {n : Nat} (a b : Nat)
    (L : List (TokL × Nat)) (R : List Nat)
    (B : ClockBudget 16 R)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::L,oddRelayFeed ((2*b+5)::R)⟩) :
    MacroAt (n+coreCount R.length)
      ⟨.mBR,(.O,1)::(.W,a+1)::L,(.W,2*b+2)::corePack (clockSweep 16 R)⟩ := by
  have P : ClockBudget 4 ((2*b+5)::R) := by
    cases R with
    | nil => exact False.elim B
    | cons h R => exact ⟨by omega,by omega,B⟩
  have E : clockSweep 4 ((2*b+5)::R)=(2*b+1)::clockSweep 16 R := by
    cases R with
    | nil => exact False.elim B
    | cons h R =>
      change (2*b+5-4)::clockSweep 16 (h::R) = _
      rw [show 2*b+5-4=2*b+1 by omega]
  have C := bBuriedFloorTallCore a (2*b+5) R L P H
  rw [E] at C
  exact C

theorem h452DigitOneTall {n : Nat} (a b z : Nat)
    (L : List (TokL × Nat)) (R : List Nat)
    (B : ClockBudget 16 R)
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,z+4)::L,oddRelayFeed ((2*b+13)::R)⟩) :
    MacroAt (n+coreCount R.length+14)
      ⟨.mBR,(.O,2)::(.W,2*b+9)::(.O,1)::(.W,2*a+6)::(.Z,0)::(.W,z+4)::L,
        oddRelayFeed (clockSweep 16 R)⟩ := by
  let k := coreCount R.length
  have H1 : MacroAt n
      ⟨.mBR,(.O,2)::(.W,(2*a+5)+2)::(.O,1)::(.W,z+4)::L,oddRelayFeed ((2*(b+4)+5)::R)⟩ := by
    rw [show 2*(b+4)+5=2*b+13 by omega]
    exact H
  have C1 := oneTall (2*a+5) (b+4) ((.O,1)::(.W,z+4)::L) R B H1
  have A1 : MacroAt (n+k)
      ⟨.mBR,(.O,1)::(.W,2*(a+3))::(.O,1)::(.W,z+4)::L,
        (.W,2*(b+4)+2)::corePack (clockSweep 16 R)⟩ := by
    simpa [k,Nat.mul_add,Nat.add_assoc] using C1
  have M1 := h452TripleWarmRelay (a+3) (b+4) (z+4) L (corePack (clockSweep 16 R)) A1
  have N : clockSweep 16 R≠[] := by
    intro I
    have Z := clockBudgetSweep 16 0 R (by decide) B
    rw [I] at Z
    exact Z
  cases E : clockSweep 16 R with
  | nil => exact (N E).elim
  | cons h S =>
    rw [E] at M1
    have H2 : MacroAt (n+k+7)
        ⟨.mBR,(.O,2)::(.W,2*(a+3))::(.Z,0)::(.W,z+4)::L,
          oddRelayFeed ((2*(b+4)+1)::h::S)⟩ := M1
    have C2 := h452DepositHeadAnyTail (b+4) (2*(a+3)) h ((.Z,0)::(.W,z+4)::L) S H2
    simpa [k,Nat.mul_add,Nat.add_assoc] using C2

#print axioms h452DigitOneTall
end BB6.H452
