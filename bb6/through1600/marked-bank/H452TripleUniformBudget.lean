import H452TripleTallIteration
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- Two extra units above the usual paid floor, on every interior
width; the terminal width only needs oddness. -/
def tripleUniform : Nat → List Nat → Prop
  | _, [] => False
  | _, [w] => w%2=1
  | fee, w::v::R => w%2=1 ∧ fee+3≤w ∧ tripleUniform (4*fee) (v::R)

theorem h452TripleUniformClock (fee : Nat) (R : List Nat) (P : tripleUniform fee R) :
    ClockBudget fee R := by
  induction R generalizing fee with
  | nil => exact P
  | cons w R ih =>
    cases R with
    | nil => exact P
    | cons v R =>
      rcases P with ⟨A,B,C⟩
      exact ⟨A,by omega,ih _ C⟩

theorem h452TripleUniformDebit (fee debit : Nat) (R : List Nat)
    (E : debit%2=0) (P : tripleUniform (fee+debit) R) :
    tripleUniform fee (clockSweep debit R) := by
  induction R generalizing fee debit with
  | nil => exact P
  | cons w R ih =>
    cases R with
    | nil =>
      change (w+debit)%2=1
      have N : w%2=1 := P
      omega
    | cons v R =>
      rcases P with ⟨A,B,C⟩
      have S : clockSweep (4*debit) (v::R) ≠ [] := by
        intro F
        have J := clockSweep_length (4*debit) (v::R)
        rw [F] at J
        contradiction
      have D : tripleUniform (4*fee) (clockSweep (4*debit) (v::R)) :=
        ih (4*fee) (4*debit) (by omega) (by simpa only [Nat.mul_add] using C)
      cases F : clockSweep (4*debit) (v::R) with
      | nil => exact (S F).elim
      | cons h W =>
        change tripleUniform fee ((w-debit)::clockSweep (4*debit) (v::R))
        rw [F] at D ⊢
        exact ⟨by omega,by omega,D⟩

theorem h452TripleUniformPays (k : Nat) (R : List Nat) (H : k<R.length)
    (P : tripleUniform 16 R) :
    tripleBankPaid k R := by
  induction k generalizing R with
  | zero => exact True.intro
  | succ k ih =>
    cases R with
    | nil => simp at H
    | cons h R =>
      cases R with
      | nil => simp at H
      | cons v R =>
        rcases P with ⟨A,B,C⟩
        have D : tripleUniform 16 (clockSweep 48 (v::R)) :=
          h452TripleUniformDebit 16 48 (v::R) (by decide) C
        have E : k < (clockSweep 48 (v::R)).length := by simp only [clockSweep_length,List.length_cons] at *; omega
        have F : ClockBudget 48 (v::R) :=
          clockBudgetMono (by decide : 48≤64) _ (h452TripleUniformClock 64 _ C)
        exact ⟨⟨(h-19)/2,by omega⟩,F,ih _ E D⟩

#print axioms h452TripleUniformPays
end BB6.H452
