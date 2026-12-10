import H452TripleTallIteration
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- Exact debit plus the required residual for an interior original
rail. A rail that becomes a head must have 19 left; any other rail
only needs enough to survive its last paid debit. -/
def tripleClosedFloor (k d : Nat) : Nat :=
  if d<k then 16*4^d+3 else 16*(4^d-4^(d-k))+1

def tripleClosedPlan (k d : Nat) : List Nat → Prop
  | [] => False
  | [w] => w%2=1
  | w::v::R => w%2=1 ∧ tripleClosedFloor k d≤w ∧ tripleClosedPlan k (d+1) (v::R)

theorem h452TripleClosedFloorPositive (k d : Nat) : 1≤tripleClosedFloor k d := by
  unfold tripleClosedFloor
  split <;> omega

theorem h452TripleClosedFloorPullback (k d : Nat) :
    tripleClosedFloor (k+1) (d+1) = 48*4^d+tripleClosedFloor k d := by
  unfold tripleClosedFloor
  by_cases H : d<k
  · rw [if_pos H,if_pos (by omega : d+1<k+1),Nat.pow_succ]
    omega
  · have L : d-k≤d := by omega
    have B : (4:Nat)^(d-k)≤4^d := Nat.pow_le_pow_right (by decide) L
    rw [if_neg H,if_neg (by omega : ¬d+1<k+1),show d+1-(k+1)=d-k by omega,Nat.pow_succ]
    omega

theorem h452TripleClosedSweep (k d : Nat) (R : List Nat)
    (P : tripleClosedPlan (k+1) (d+1) R) :
    tripleClosedPlan k d (clockSweep (48*4^d) R) := by
  induction R generalizing d with
  | nil => exact False.elim P
  | cons w R ih =>
    cases R with
    | nil =>
      change (w+48*4^d)%2=1
      have W : w%2=1 := P
      omega
    | cons h R =>
      rcases P with ⟨A,B,C⟩
      have S : clockSweep (48*4^(d+1)) (h::R) ≠ [] := by
        intro F
        have J := clockSweep_length (48*4^(d+1)) (h::R)
        rw [F] at J
        contradiction
      have Q : 4*(48*4^d)=48*4^(d+1) := by rw [Nat.pow_succ]; omega
      have D := ih (d+1) C
      have G := h452TripleClosedFloorPullback k d
      change tripleClosedPlan k d ((w-48*4^d)::clockSweep (4*(48*4^d)) (h::R))
      rw [Q]
      cases Y : clockSweep (48*4^(d+1)) (h::R) with
      | nil => exact (S Y).elim
      | cons g W =>
        rw [Y] at D
        refine ⟨by omega,by omega,D⟩

theorem h452TripleClosedFirstClock (k d : Nat) (R : List Nat)
    (P : tripleClosedPlan (k+1) (d+1) R) :
    ClockBudget (48*4^d) R := by
  induction R generalizing d with
  | nil => exact False.elim P
  | cons w R ih =>
    cases R with
    | nil => exact P
    | cons v R =>
      rcases P with ⟨W,F,H⟩
      have B := h452TripleClosedFloorPullback k d
      have N := h452TripleClosedFloorPositive k d
      have E : 4*(48*4^d)=48*4^(d+1) := by rw [Nat.pow_succ]; omega
      refine ⟨W,by omega,?_⟩
      rw [E]
      exact ih (d+1) H

/-- A single pass over the original bank suffices to check a finite
repetition, without recursively constructing all intermediate banks. -/
theorem h452TripleClosedPrepay (k : Nat) (R : List Nat)
    (N : k<R.length) (P : tripleClosedPlan k 0 R) : tripleBankPaid k R := by
  induction k generalizing R with
  | zero => exact True.intro
  | succ k ih =>
    cases R with
    | nil => exact False.elim P
    | cons w R =>
      cases R with
      | nil => simp at N
      | cons v R =>
        rcases P with ⟨O,F,T⟩
        have M : 19≤w := by simpa [tripleClosedFloor] using F
        have B : ClockBudget 48 (v::R) := by
          simpa using h452TripleClosedFirstClock k 0 (v::R) T
        have D : tripleClosedPlan k 0 (clockSweep 48 (v::R)) := by
          simpa using h452TripleClosedSweep k 0 (v::R) T
        have L : k<(clockSweep 48 (v::R)).length := by simp only [clockSweep_length,List.length_cons] at *; omega
        exact ⟨⟨(w-19)/2,by omega⟩,B,ih _ L D⟩

#print axioms h452TripleClosedPrepay
end BB6.H452
