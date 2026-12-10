import H452TripleTallBlock
import H452DigitOneTall
namespace BB6.H452
set_option maxHeartbeats 1500000

def digitBlockTime (m : Nat) (R : List Nat) : Nat :=
  m*coreCount R.length + (match m with | 0 => 7 | 1 => 14 | 2 => 39 | _ => 46)

private theorem digitSweepZero (R : List Nat) : clockSweep 0 R = R := by
  induction R with
  | nil => rfl
  | cons h R ih => cases R <;> simp [clockSweep,ih]

/-- All four paid dispatch cases use original machine semantics. The
number of chosen tall calls may come from a marked digit; no maximal
skip assumption is needed to take the exact literal connector. -/
theorem h452DigitPhaseStep {n : Nat} (m a b z : Nat)
    (L : List (TokL × Nat)) (R : List Nat) (M : m≤3)
    (B : ClockBudget (16*m) R)
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,z+4)::L,oddRelayFeed ((2*b+19)::R)⟩) :
    ∃ a' z' L', MacroAt (n+digitBlockTime m R)
      ⟨.mBR,(.O,2)::(.W,2*a'+7)::(.O,1)::(.W,z'+4)::L',
        oddRelayFeed (clockSweep (16*m) R)⟩ := by
  have E : 2*(b+3)+13=2*b+19 := by omega
  have A : MacroAt n
    ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,z+4)::L,oddRelayFeed ((2*(b+3)+13)::R)⟩ := by rwa [E]
  have C : m=0 ∨ m=1 ∨ m=2 ∨ m=3 := by omega
  rcases C with rfl|rfl|rfl|rfl
  · cases R with
    | nil => exact False.elim B
    | cons h S =>
      have F : MacroAt n
        ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,z+4)::L,
          oddRelayFeed ((2*(b+9)+1)::h::S)⟩ := by
        rw [show 2*(b+9)+1=2*b+19 by omega]
        exact H
      have T := h452DepositHeadAnyTail (b+9) (2*a+7) h ((.O,1)::(.W,z+4)::L) S F
      exact ⟨b+6,2*a+3,(.O,1)::(.W,z+4)::L,by
        simpa [digitBlockTime,digitSweepZero,Nat.mul_add,Nat.add_assoc] using T⟩
  · have T := h452DigitOneTall a (b+3) z L R B A
    exact ⟨b+4,2*a+2,(.Z,0)::(.W,z+4)::L,by
      simpa [digitBlockTime,Nat.mul_add,Nat.add_assoc] using T⟩
  · have T := h452TripleTwoTallExit a (b+3) z L R B A
    exact ⟨b+2,2*a+1,(.O,1)::(.W,0)::(.Z,0)::(.W,z+2)::L,by
      simpa [digitBlockTime,Nat.mul_add,Nat.add_assoc] using T⟩
  · have T := h452TripleTallBlock a (b+3) z L R B A
    exact ⟨b,2*a,(.Z,0)::(.W,0)::(.Z,0)::(.W,z+2)::L,by
      simpa [digitBlockTime,Nat.mul_add,Nat.add_assoc] using T⟩

#print axioms h452DigitPhaseStep
end BB6.H452
