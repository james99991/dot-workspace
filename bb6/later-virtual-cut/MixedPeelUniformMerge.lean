import MixedOldStripBudget
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452ClockBudgetTakeBeforeEnd (q : Nat) (A : List Nat) (H : ClockBudget q A) :
    dTwoFloorDepositBudget q (A.take (A.length-1)) := by
  induction A generalizing q with
  | nil => trivial
  | cons h A ih =>
    cases A with
    | nil => trivial
    | cons a A =>
      change dTwoFloorDepositBudget q ((h::a::A).take ((a::A).length))
      have K : (a::A).length=((a::A).length-1)+1 := by simp
      have T : (h::a::A).take ((a::A).length)=h::(a::A).take ((a::A).length-1) := by
        exact congrArg (fun k : Nat => (h::a::A).take k) K
      rw [T]
      exact ⟨H.1,H.2.1,ih (4*q) H.2.2⟩

theorem h452PeelUniformMerge (b e k s : Nat) (A : List Nat)
    (L : k<A.length) (E : e≤s)
    (P : h452UniformDeposit b e (A.take k))
    (O : ClockBudget (b*4^k+s) (A.drop k)) :
    h452UniformDeposit b e (A.take (A.length-1)) := by
  let V := A.take (A.length-1)
  have Ct : V.take k=A.take k := by
    change (A.take (A.length-1)).take k=_
    rw [List.take_take,Nat.min_eq_left (by omega)]
  have Cs : (V.take k).length=k := by rw [Ct,List.length_take,Nat.min_eq_left (by omega)]
  have Cd : V.drop k=(A.drop k).take ((A.drop k).length-1) := by
    change (A.take (A.length-1)).drop k=_
    rw [List.drop_take,List.length_drop]
    rw [show A.length-1-k=A.length-k-1 by omega]
  change h452UniformDeposit b e V
  rw [←List.take_append_drop k V]
  refine (h452UniformDepositAppend b e _ _).2 ⟨Ct.symm ▸ P,?_⟩
  rw [Cs,Cd]
  exact h452DepositBudgetToUniform _ (by omega) (h452ClockBudgetTakeBeforeEnd _ _ O)

#print axioms h452PeelUniformMerge
end BB6.H452
