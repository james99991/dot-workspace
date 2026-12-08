import MixedUniformNeeds
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452UniformTake (s e : Nat) (A : List Nat) (H : h452UniformDeposit s e A)
    (n : Nat) : h452UniformDeposit s e (A.take n) := by
  induction n generalizing A s with
  | zero => trivial
  | succ n ih =>
    cases A with
    | nil => trivial
    | cons h A =>
      obtain ⟨O,Y,T⟩ := H
      exact ⟨O,Y,ih (4*s) A T⟩

private theorem depositSweepEq (k : Nat) (V : List Nat) :
    dTwoFloorDepositSweep k V=sweepOlderPrefix k V := by
  induction V generalizing k with
  | nil => rfl
  | cons h V ih =>
    simp only [dTwoFloorDepositSweep,sweepOlderPrefix,ih]

theorem h452UniformTerminalWordThreshold (u : Nat) (V : List Nat)
    (U : 3≤u) (L : 3≤V.length) (B : h452UniformDeposit 32 2 V) :
    h452UniformWordThreshold
      (((dTwoFloorDepositSweep 16 V).reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0]) := by
  let A := dTwoFloorDepositSweep 16 V
  have K : h452UniformDeposit 16 2 A := by
    rw [show A=sweepOlderPrefix 16 V from depositSweepEq 16 V]
    exact h452UniformSpend 32 16 2 V (by decide) B (by decide)
  have Len : ∀ (k : Nat) (V : List Nat), (dTwoFloorDepositSweep k V).length=V.length := by
    intro k V
    induction V generalizing k with
    | nil => rfl
    | cons h V ih => simp [dTwoFloorDepositSweep,ih]
  have LA : 3≤A.length := by simpa only [A,Len] using L
  let P := A.take (A.length-3)
  have BP : h452UniformDeposit 16 2 P := h452UniformTake 16 2 A K _
  have E : A.reverse.drop 3=P.reverse := by
    dsimp only [P]
    rw [List.reverse_take]
    have R : A.length-(A.length-3)=3 := by omega
    rw [R]
  change h452UniformWordThreshold ((A.reverse.drop 3).map (fun n => (n-1)/2)++[u-2,0])
  rw [E]
  exact h452UniformThresholdFromSurvivingTerminal P u BP U

#print axioms h452UniformTerminalWordThreshold
end BB6.H452
