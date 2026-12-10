import F321
namespace BB6.F321
theorem f321AnyOutputInPhaseOneEven (a d x : Nat) (H : step a d=some (x,1)) :
    x%2=0 := by
  unfold step at H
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
#print axioms f321AnyOutputInPhaseOneEven
end BB6.F321
