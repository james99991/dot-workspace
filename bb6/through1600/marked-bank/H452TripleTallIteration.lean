import H452TripleTallBlock
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def tripleBankStep : List Nat → List Nat
  | [] => []
  | _::R => clockSweep 48 R

def tripleBankRun (k : Nat) (R : List Nat) : List Nat :=
  match k with
  | 0 => R
  | k+1 => tripleBankRun k (tripleBankStep R)

/-- For repetition the removed right head must also become the next
tall left head. This needs 19 rather than the single-block floor 13. -/
def tripleBankPaid : Nat → List Nat → Prop
  | 0, _ => True
  | k+1, [] => False
  | k+1, p::R =>
    (∃ b, p=2*b+19) ∧ ClockBudget 48 R ∧ tripleBankPaid k (clockSweep 48 R)

def tripleBankTime : Nat → List Nat → Nat
  | 0, _ => 0
  | k+1, [] => 0
  | k+1, _::R => (3*coreCount R.length+46)+tripleBankTime k (clockSweep 48 R)

theorem h452TriplePaidIterate {n : Nat} (k a z : Nat)
    (L : List (TokL × Nat)) (R : List Nat)
    (B : tripleBankPaid k R)
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,z+4)::L,oddRelayFeed R⟩) :
    ∃ a' z' L', MacroAt (n+tripleBankTime k R)
      ⟨.mBR,(.O,2)::(.W,2*a'+7)::(.O,1)::(.W,z'+4)::L',
        oddRelayFeed (tripleBankRun k R)⟩ := by
  induction k generalizing n a z L R with
  | zero => exact ⟨a,z,L,by simpa [tripleBankTime,tripleBankRun] using H⟩
  | succ k ih =>
    cases R with
    | nil => exact False.elim B
    | cons h R =>
      obtain ⟨⟨b,rfl⟩,P,N⟩ := B
      have E : 2*(b+3)+13=2*b+19 := by omega
      have A : MacroAt n
        ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,z+4)::L,
          oddRelayFeed ((2*(b+3)+13)::R)⟩ := by rwa [E]
      have T := h452TripleTallBlock a (b+3) z L R P A
      have M : MacroAt (n+(3*coreCount R.length+46))
        ⟨.mBR,(.O,2)::(.W,2*b+7)::(.O,1)::(.W,2*a+4)::(.Z,0)::(.W,0)::(.Z,0)::(.W,z+2)::L,
          oddRelayFeed (clockSweep 48 R)⟩ := by
        simpa [Nat.mul_add,Nat.add_assoc] using T
      obtain ⟨a',z',L',C⟩ := ih b (2*a) ((.Z,0)::(.W,0)::(.Z,0)::(.W,z+2)::L) (clockSweep 48 R) N M
      exact ⟨a',z',L',by simpa [tripleBankTime,tripleBankRun,tripleBankStep,Nat.add_assoc] using C⟩

#print axioms h452TriplePaidIterate
end BB6.H452
