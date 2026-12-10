import H452SymbolicCore

namespace BB6.H452.Symbolic

/-- Tail-recursive traversal avoids building a long chain of pending
clock additions when a certificate contains thousands of ticks. -/
def replayAcc : List Bool → SymConfig → Nat → Option (Nat × SymConfig)
  | [], s, a => some (a,s)
  | f::fs, s, a =>
    match tick f s with
    | none => none
    | some (d,u) => replayAcc fs u (a+d)

theorem replayAcc_sound (env : Nat → Nat) (fs : List Bool) {s t : SymConfig}
    {a n k : Nat} (Run : replayAcc fs s a=some (k,t))
    (At : MacroAt (n+a) (interp env s)) : MacroAt (n+k) (interp env t) := by
  induction fs generalizing a s with
  | nil =>
    simp [replayAcc] at Run
    obtain ⟨rfl,rfl⟩ := Run
    exact At
  | cons f fs ih =>
    cases V : tick f s with
    | none => simp [replayAcc,V] at Run
    | some out =>
      obtain ⟨d,u⟩ := out
      simp only [replayAcc,V] at Run
      apply ih Run
      rw [←Nat.add_assoc]
      exact tick_sound env f V At

theorem replayTail_sound (env : Nat → Nat) (fs : List Bool) {s t : SymConfig}
    {n k : Nat} (Run : replayAcc fs s 0=some (k,t))
    (At : MacroAt n (interp env s)) : MacroAt (n+k) (interp env t) :=
  replayAcc_sound env fs Run (by simpa only [Nat.add_zero] using At)

#print axioms replayTail_sound
end BB6.H452.Symbolic
