import F321HFResetRay
namespace BB6.F321

def counterTotal (s : Nat × Nat) : Nat := s.1+s.2+4

theorem counterTotalStepStrict (a d x y : Nat) (H : step a d = some (x,y)) :
    counterTotal (a,d) < counterTotal (x,y) := by
  unfold step at H
  unfold counterTotal
  split at H
  · simp only [Option.some.injEq,Prod.mk.injEq] at H
    omega
  · split at H
    · contradiction
    · split at H
      · simp only [Option.some.injEq,Prod.mk.injEq] at H
        omega
      · split at H
        · simp only [Option.some.injEq,Prod.mk.injEq] at H
          omega
        · split at H <;> simp only [Option.some.injEq,Prod.mk.injEq] at H <;> omega

theorem counterTotalRunLower (n : Nat) (s t : Nat × Nat) (H : run n s = some t) :
    counterTotal s+n≤counterTotal t := by
  induction n generalizing s with
  | zero =>
    have E : s=t := Option.some.inj H
    simp [E]
  | succ n ih =>
    obtain ⟨a,d⟩ := s
    cases Q : step a d with
    | none => simp [run,Q] at H
    | some u =>
      obtain ⟨x,y⟩ := u
      simp only [run,Q] at H
      have P := counterTotalStepStrict a d x y Q
      have L := ih (x,y) H
      omega

#print axioms counterTotalStepStrict
#print axioms counterTotalRunLower
end BB6.F321
