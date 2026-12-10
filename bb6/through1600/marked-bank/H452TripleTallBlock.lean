import H452TripleWarmRelay
import H452TripleMiddleRelay
import H452TripleRebaseLiteral
import H452PayerSevenLiteral
import ShallowD2Core
import UnifiedMixedSuffix0

namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem tripleTall {n : Nat} (a b : Nat)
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

/-- The measured 49-call block with three paid tall cores. A 48-unit
budget on the bank behind its first width pays every core. The first
width is deposited on the left; the rest of the right widths keep
their post-debit values and move one index closer to the head. -/
theorem h452TripleTallBlock {n : Nat} (a b z : Nat)
    (L : List (TokL × Nat)) (R : List Nat)
    (B : ClockBudget 48 R)
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,z+4)::L,oddRelayFeed ((2*b+13)::R)⟩) :
    MacroAt (n+3*coreCount R.length+46)
      ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,2*a+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,z+2)::L,
        oddRelayFeed (clockSweep 48 R)⟩ := by
  let k := coreCount R.length
  have H1 : MacroAt n
      ⟨.mBR,(.O,2)::(.W,(2*a+5)+2)::(.O,1)::(.W,z+4)::L,oddRelayFeed ((2*(b+4)+5)::R)⟩ := by
    rw [show 2*(b+4)+5=2*b+13 by omega]
    exact H
  have C1 := tripleTall (2*a+5) (b+4) ((.O,1)::(.W,z+4)::L) R
     (clockBudgetMono (by decide : 16≤48) R B) H1
  have A1 : MacroAt (n+k)
      ⟨.mBR,(.O,1)::(.W,2*(a+3))::(.O,1)::(.W,z+4)::L,
        (.W,2*(b+4)+2)::corePack (clockSweep 16 R)⟩ := by
    simpa [k,Nat.mul_add,Nat.add_assoc] using C1
  have M1 := h452TripleWarmRelay (a+3) (b+4) (z+4) L (corePack (clockSweep 16 R)) A1
  have H2 : MacroAt (n+k+7)
      ⟨.mBR,(.O,2)::(.W,(2*a+4)+2)::(.Z,0)::(.W,z+4)::L,
        oddRelayFeed ((2*(b+2)+5)::clockSweep 16 R)⟩ := by
    simpa [oddRelayFeed,Nat.mul_add,Nat.add_assoc] using M1
  have P2 : ClockBudget 16 (clockSweep 16 R) :=
    clockBudgetSweep 16 16 R (by decide) (clockBudgetMono (by decide : 32≤48) R B)
  have C2 := tripleTall (2*a+4) (b+2) ((.Z,0)::(.W,z+4)::L) (clockSweep 16 R) P2 H2
  rw [clockSweep_length,clockSweep_add] at C2
  have A2 : MacroAt (n+k+7+k)
      ⟨.mBR,(.O,1)::(.W,2*a+5)::(.Z,0)::(.W,z+4)::L,
        (.W,2*b+6)::corePack (clockSweep 32 R)⟩ := by
    simpa [k,Nat.mul_add,Nat.add_assoc] using C2
  have M2 := h452TripleMiddleRelay a b z L (corePack (clockSweep 32 R)) A2
  have H3 : MacroAt (n+k+7+k+25)
      ⟨.mBR,(.O,2)::(.W,(2*a+3)+2)::(.O,1)::(.W,0)::(.Z,0)::(.W,z+2)::L,
        oddRelayFeed ((2*b+5)::clockSweep 32 R)⟩ := M2
  have P3 : ClockBudget 16 (clockSweep 32 R) := clockBudgetSweep 32 16 R (by decide) B
  have C3 := tripleTall (2*a+3) b ((.O,1)::(.W,0)::(.Z,0)::(.W,z+2)::L) (clockSweep 32 R) P3 H3
  rw [clockSweep_length,clockSweep_add] at C3
  have A3 : MacroAt (n+k+7+k+25+k)
      ⟨.mBR,(.O,1)::(.W,2*(a+2))::(.O,1)::(.W,0)::(.Z,0)::(.W,z+2)::L,
        (.W,2*b+2)::corePack (clockSweep 48 R)⟩ := by
    simpa [k,Nat.mul_add,Nat.add_assoc] using C3
  have M3 := h452TripleWarmRelay (a+2) b 0 ((.Z,0)::(.W,z+2)::L) (corePack (clockSweep 48 R)) A3
  have N : clockSweep 48 R≠[] := by
    intro I
    have Z := clockBudgetSweep 48 0 R (by decide) B
    rw [I] at Z
    exact Z
  cases E : clockSweep 48 R with
  | nil => exact (N E).elim
  | cons h S =>
    rw [E] at M3
    have H4 : MacroAt (n+k+7+k+25+k+7)
        ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,z+2)::L,
          oddRelayFeed ((2*b+1)::h::S)⟩ := by
      simpa [oddRelayFeed,Nat.mul_add,Nat.add_assoc] using M3
    have C4 := h452TripleRebaseLiteral b (2*a+4) h ((.W,0)::(.Z,0)::(.W,z+2)::L) S H4
    have T : n+k+7+k+25+k+7+7=n+3*k+46 := by omega
    rw [T] at C4
    exact C4

theorem h452TripleTallBlockClock (R : List Nat) :
    3*coreCount R.length+46 = 216*4^R.length-11 := by
  have A := coreCount_formula R.length
  have B : 0 < (4:Nat)^R.length := Nat.pow_pos (by decide)
  omega

/-- The measured depleted exit uses two paid tall calls and the
literal head-deposit connector instead of the third tall call. The
right bank can have only the 32-unit budget needed for the two cores. -/
theorem h452TripleTwoTallExit {n : Nat} (a b z : Nat)
    (L : List (TokL × Nat)) (R : List Nat)
    (B : ClockBudget 32 R)
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,z+4)::L,oddRelayFeed ((2*b+13)::R)⟩) :
    MacroAt (n+2*coreCount R.length+39)
      ⟨.mBR,(.O,2)::(.W,2*b+5)::(.O,1)::(.W,2*a+5)::(.O,1)::(.W,0)::(.Z,0)::(.W,z+2)::L,
        oddRelayFeed (clockSweep 32 R)⟩ := by
  let k := coreCount R.length
  have H1 : MacroAt n
      ⟨.mBR,(.O,2)::(.W,(2*a+5)+2)::(.O,1)::(.W,z+4)::L,oddRelayFeed ((2*(b+4)+5)::R)⟩ := by
    rw [show 2*(b+4)+5=2*b+13 by omega]
    exact H
  have C1 := tripleTall (2*a+5) (b+4) ((.O,1)::(.W,z+4)::L) R
     (clockBudgetMono (by decide : 16≤32) R B) H1
  have A1 : MacroAt (n+k)
      ⟨.mBR,(.O,1)::(.W,2*(a+3))::(.O,1)::(.W,z+4)::L,
        (.W,2*(b+4)+2)::corePack (clockSweep 16 R)⟩ := by
    simpa [k,Nat.mul_add,Nat.add_assoc] using C1
  have M1 := h452TripleWarmRelay (a+3) (b+4) (z+4) L (corePack (clockSweep 16 R)) A1
  have H2 : MacroAt (n+k+7)
      ⟨.mBR,(.O,2)::(.W,(2*a+4)+2)::(.Z,0)::(.W,z+4)::L,
        oddRelayFeed ((2*(b+2)+5)::clockSweep 16 R)⟩ := by
    simpa [oddRelayFeed,Nat.mul_add,Nat.add_assoc] using M1
  have P2 : ClockBudget 16 (clockSweep 16 R) :=
    clockBudgetSweep 16 16 R (by decide) B
  have C2 := tripleTall (2*a+4) (b+2) ((.Z,0)::(.W,z+4)::L) (clockSweep 16 R) P2 H2
  rw [clockSweep_length,clockSweep_add] at C2
  have A2 : MacroAt (n+k+7+k)
      ⟨.mBR,(.O,1)::(.W,2*a+5)::(.Z,0)::(.W,z+4)::L,
        (.W,2*b+6)::corePack (clockSweep 32 R)⟩ := by
    simpa [k,Nat.mul_add,Nat.add_assoc] using C2
  have M2 := h452TripleMiddleRelay a b z L (corePack (clockSweep 32 R)) A2
  have N : clockSweep 32 R≠[] := by
    intro I
    have Z := clockBudgetSweep 32 0 R (by decide) B
    rw [I] at Z
    exact Z
  cases E : clockSweep 32 R with
  | nil => exact (N E).elim
  | cons h S =>
    rw [E] at M2
    have H3 : MacroAt (n+k+7+k+25)
      ⟨.mBR,(.O,2)::(.W,2*a+5)::(.O,1)::(.W,0)::(.Z,0)::(.W,z+2)::L,
        oddRelayFeed ((2*(b+2)+1)::h::S)⟩ := by
      simpa [oddRelayFeed,Nat.mul_add,Nat.add_assoc] using M2
    have X := h452PayerSevenLiteral (b+2) (2*a+5) h ((.Z,0)::(.W,z+2)::L) S H3
    have T : n+k+7+k+25+7=n+2*k+39 := by omega
    rw [T] at X
    simpa [k,Nat.mul_add,Nat.add_assoc] using X

#print axioms h452TripleTwoTallExit

#print axioms h452TripleTallBlock
#print axioms h452TripleTallBlockClock
end BB6.H452
