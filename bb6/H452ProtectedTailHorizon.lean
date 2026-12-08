import Lean
namespace BB6.H452

/-- A fixed-depth inherited width is charged 2119D per complete
nine-event return, if the same guarded phase repeats. A finite
width cannot continue to pay that bill forever. -/
theorem h452ProtectedTailHorizon (w D : Nat) (D0 : 0<D) (W : 2≤w) :
    let k := (w-2)/(2119*D)+1
    w-k*(2119*D)<2 := by
  let bill := 2119*D
  have B : 0<bill := Nat.mul_pos (by decide) D0
  have R := Nat.mod_lt (w-2) B
  have E := Nat.mod_add_div (w-2) bill
  change w-((w-2)/bill+1)*bill<2
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm ((w-2)/bill) bill]
  omega

/-- If consecutive old rails carry a quarter-budget stair of
896, they run out after ordinary gaps separated by exactly 64
cycles. The leading rail is uniquely first in this family. -/
theorem h452QuarterBudgetStair (Q j : Nat) :
    (Q+896*j)/14=Q/14+64*j := by
  have E : 896*j=14*(64*j) := by omega
  rw [E,Nat.add_mul_div_left _ _ (by decide : 0<14)]

theorem h452QuarterBudgetFirst (Q : Nat) (j : Nat) (J : 0<j) :
    Q/14<(Q+896*j)/14 := by
  rw [h452QuarterBudgetStair]
  omega

theorem h452ProtectedTailForecast58 :
    (430:Nat)/14=30 ∧ (430:Nat)%14=10 ∧
    ∀ j, (430+896*(j+1))/14=94+64*j := by
  refine ⟨rfl,rfl,?_⟩
  intro j
  rw [h452QuarterBudgetStair]
  omega

#print axioms h452ProtectedTailHorizon
#print axioms h452QuarterBudgetStair
#print axioms h452QuarterBudgetFirst
#print axioms h452ProtectedTailForecast58
end BB6.H452
