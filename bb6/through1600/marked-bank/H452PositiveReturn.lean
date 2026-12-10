import H452SymbolicCore

namespace BB6.H452

/-- A terminal macro cannot have any later exact blank-run witness. -/
theorem h452TerminalBlocksLater {m n : Nat} {s t : Config}
    (At : MacroAt m s) (Stop : stepMacro s=none)
    (Later : MacroAt n t) (Less : m<n) : False := by
  induction Later with
  | root => omega
  | @next k p t Before Move ih =>
    by_cases E : m=k
    · subst k
      have Eq := macroAtUnique At Before
      subst p
      rw [Stop] at Move
      contradiction
    · exact ih (by omega)

/-- A6-style positive returns, expressed in H452's existing
blank-rooted macro semantics. The predicate can be a union of
families, and the number of transfers made before re-entry can vary. -/
def H452PositiveReturn (P : Config → Prop) : Prop :=
  ∀ n s, MacroAt n s → P s →
    ∃ k t, 0<k ∧ MacroAt (n+k) t ∧ P t

theorem h452UnboundedOfPositiveReturn {P : Config → Prop}
    (Entry : ∃ n s, MacroAt n s ∧ P s) (Return : H452PositiveReturn P) :
    ∀ B, ∃ n s, B≤n ∧ MacroAt n s ∧ P s := by
  intro B
  induction B with
  | zero =>
    obtain ⟨n,s,At,G⟩ := Entry
    exact ⟨n,s,Nat.zero_le n,At,G⟩
  | succ B ih =>
    obtain ⟨n,s,L,At,G⟩ := ih
    obtain ⟨k,t,K,To,T⟩ := Return n s At G
    exact ⟨n+k,t,by omega,To,T⟩

/-- An authentic start in a positively returning family rules out
a terminal macro at any finite time, even before the family entry.
The return property, not the finite prefix, is the main obligation. -/
theorem h452NoTerminalOfPositiveReturn {P : Config → Prop}
    (Entry : ∃ n s, MacroAt n s ∧ P s) (Return : H452PositiveReturn P) :
    ¬ ∃ s, MacroReach s ∧ stepMacro s=none := by
  rintro ⟨s,Reach,Stop⟩
  obtain ⟨m,At⟩ := macroReachAt Reach
  obtain ⟨n,t,L,To,_⟩ := h452UnboundedOfPositiveReturn Entry Return (m+1)
  exact h452TerminalBlocksLater At Stop To (by omega)

#print axioms h452TerminalBlocksLater
#print axioms h452NoTerminalOfPositiveReturn
end BB6.H452
