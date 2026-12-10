import H452CanonW10LeanReach

namespace BB6.H452
set_option maxHeartbeats 1500000

private theorem terminalCannotHaveLaterMacro {n : Nat} {s : Config}
    (At : MacroAt n s) {m : Nat} {t : Config} (T : MacroAt m t)
    (Stop : stepMacro t = none) (Later : m<n) : False := by
  induction At with
  | root => omega
  | @next k u v Au UV ih =>
    by_cases E : m=k
    · subst m
      have Q := macroAtUnique T Au
      rw [Q,UV] at Stop
      contradiction
    · exact ih (by omega)

/-- A6-style positive return criterion on the exact indexed H452
macro path. This holds of a family, not a long single finite replay. -/
theorem h452NoMacroHaltOfInductiveFamily (P : Config → Prop)
    (Entry : ∃ n s, MacroAt n s ∧ P s)
    (Ret : ∀ {n s}, MacroAt n s → P s →
      ∃ k t, n<k ∧ MacroAt k t ∧ P t) :
    ¬ ∃ s, MacroReach s ∧ stepMacro s = none := by
  have Unbounded (i : Nat) : ∃ n s, i≤n ∧ MacroAt n s ∧ P s := by
    induction i with
    | zero =>
      obtain ⟨n,s,At,Good⟩ := Entry
      exact ⟨n,s,Nat.zero_le _,At,Good⟩
    | succ i ih =>
      obtain ⟨n,s,G,At,Good⟩ := ih
      obtain ⟨k,t,H,At',Good'⟩ := Ret At Good
      exact ⟨k,t,by omega,At',Good'⟩
  rintro ⟨s,S,Stop⟩
  obtain ⟨m,T⟩ := macroReachAt S
  obtain ⟨n,t,L,A,_⟩ := Unbounded (m+1)
  exact terminalCannotHaveLaterMacro A T Stop (by omega)

/-- A Skelet-style reset does not have to replenish the normal
reserve at every step. A separate well-founded countdown suffices,
provided every reset case returns to the ordinary donor family. -/
theorem h452ResolveRankedReset (Bank Reset : Config → Prop) (rank : Config → Nat)
    (ResetStep : ∀ {n s}, MacroAt n s → Reset s →
      Bank s ∨ ∃ k t, n<k ∧ MacroAt k t ∧ (Bank t ∨ (Reset t ∧ rank t<rank s)))
    {n s} (At : MacroAt n s) (R : Reset s) :
    ∃ k t, n≤k ∧ MacroAt k t ∧ Bank t := by
  have H (r : Nat) : ∀ {m u}, rank u=r → MacroAt m u → Reset u →
      ∃ k t, m≤k ∧ MacroAt k t ∧ Bank t := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro m u E A U
      rcases ResetStep A U with B | ⟨k,t,K,T,B | ⟨R,D⟩⟩
      · exact ⟨m,u,Nat.le_refl _,A,B⟩
      · exact ⟨k,t,Nat.le_of_lt K,T,B⟩
      · obtain ⟨l,v,L,V,W⟩ := ih (rank t) (by omega) rfl T R
        exact ⟨l,v,by omega,V,W⟩
  exact H (rank s) rfl At R

/-- Two obligations for a machine-specific proof: every funded
donor reaches another donor or a reset, and every reset decreases a
rank until it reaches a donor. The real blank entry is a third
obligation. This theorem establishes no H452 verdict on its own. -/
theorem h452NoMacroHaltOfDonorAndReset (Bank Reset : Config → Prop) (rank : Config → Nat)
    (Entry : ∃ n s, MacroAt n s ∧ Bank s)
    (DonorStep : ∀ {n s}, MacroAt n s → Bank s →
      ∃ k t, n<k ∧ MacroAt k t ∧ (Bank t ∨ Reset t))
    (ResetStep : ∀ {n s}, MacroAt n s → Reset s →
      Bank s ∨ ∃ k t, n<k ∧ MacroAt k t ∧ (Bank t ∨ (Reset t ∧ rank t<rank s))) :
    ¬ ∃ s, MacroReach s ∧ stepMacro s = none := by
  apply h452NoMacroHaltOfInductiveFamily Bank Entry
  intro n s A B
  obtain ⟨k,t,K,T,H⟩ := DonorStep A B
  cases H with
  | inl F => exact ⟨k,t,K,T,F⟩
  | inr F =>
      obtain ⟨l,v,L,V,W⟩ := h452ResolveRankedReset Bank Reset rank ResetStep T F
      exact ⟨l,v,by omega,V,W⟩

#print axioms h452NoMacroHaltOfInductiveFamily
#print axioms h452NoMacroHaltOfDonorAndReset
end BB6.H452
