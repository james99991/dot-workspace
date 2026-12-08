import MixedUniformBudget
import ShallowD2CapsBase
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452UniformDepositAppend (q e : Nat) (A B : List Nat) :
    h452UniformDeposit q e (A++B) ↔
      h452UniformDeposit q e A ∧ h452UniformDeposit (q*4^A.length) e B := by
  induction A generalizing q with
  | nil => simp [h452UniformDeposit]
  | cons a A ih =>
    simp only [List.cons_append,h452UniformDeposit,List.length_cons,Nat.pow_succ]
    rw [show q*(4^A.length*4)=(4*q)*4^A.length by ac_rfl,ih]
    simp [and_assoc]

theorem h452UniformDepositDrop (q e n : Nat) (A : List Nat) (H : h452UniformDeposit q e A) :
    h452UniformDeposit (q*4^n) e (A.drop n) := by
  induction n generalizing q A with
  | zero => simpa using H
  | succ n ih =>
    cases A with
    | nil => trivial
    | cons h A =>
      change h452UniformDeposit (q*4^(n+1)) e (A.drop n)
      rw [Nat.pow_succ,show q*(4^n*4)=(4*q)*4^n by ac_rfl]
      exact ih (4*q) A H.2.2

private theorem o2PrefixSweep (k p q : Nat) (P : List Nat) :
    clockSweep k (P++[p,q]) =
      sweepOlderPrefix k P++[p-k*4^P.length,q+4*(k*4^P.length)] := by
  induction P generalizing k with
  | nil => simp [clockSweep,sweepOlderPrefix]
  | cons a P ih =>
    have E : clockSweep k ((a::P)++[p,q])=(a-k)::clockSweep (4*k) (P++[p,q]) := by
      cases P <;> rfl
    rw [E,ih]
    simp only [sweepOlderPrefix,List.length_cons,Nat.pow_succ,List.cons_append]
    rw [show k*(4^P.length*4)=(4*k)*4^P.length by ac_rfl]

theorem h452OldPeelTailUniform (j : Nat) (Y : List Nat) (LY : Y.length=352)
    (H : h452UniformDeposit (48*4^(j+13)-76250534) 2 Y) (J : 1≤j) :
    let N := 4^(j+365)
    let e := 16*4^(j+13)-76250534
    let A := clockSweep e (Y++[48*N+2783241,64*N+1])
    h452UniformDeposit (32*4^(j+15)) 2 ((A.take (A.length-1)).drop 2) := by
  let D := (4:Nat)^(j+13)
  let N := (4:Nat)^(j+365)
  let e := 16*D-76250534
  let A := clockSweep e (Y++[48*N+2783241,64*N+1])
  have D0 : 76250534≤16*D := by
    have H := Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (show 13≤j+13 by omega)
    exact Nat.le_trans (by decide : 76250534≤16*4^13) (Nat.mul_le_mul_left 16 H)
  have Budget : 48*D-76250534-e=32*D := by dsimp only [e]; omega
  have B := h452UniformSpend (48*D-76250534) e 2 Y (by dsimp only [e]; omega) H (by dsimp only [e]; omega)
  rw [Budget] at B
  have ND : N=D*4^352 := by
    dsimp only [N,D]
    rw [←Nat.pow_add]
  have C : 48*N+2783241-e*4^Y.length≥(32*D)*4^Y.length+3 := by
    rw [LY,ND,Nat.mul_assoc]
    have K : e*4^352≤(16*D)*4^352 := Nat.mul_le_mul_right _ (by dsimp only [e]; omega)
    rw [Nat.mul_assoc] at K
    have U : (48:Nat)*(D*4^352) = 32*(D*4^352)+16*(D*4^352) := by omega
    rw [U]
    omega
  have O : (48*N+2783241-e*4^Y.length)%2=1 := by
    have E : e%2=0 := by dsimp only [e]; omega
    have T : (e*4^Y.length)%2=0 := by rw [Nat.mul_mod,E,Nat.zero_mul]
    omega
  have Z (k : Nat) (P : List Nat) : (sweepOlderPrefix k P).length=P.length := by
    induction P generalizing k with
    | nil => rfl
    | cons p P ih => simp only [sweepOlderPrefix,List.length_cons,ih]
  let P := sweepOlderPrefix e Y
  let W := 48*N+2783241-e*4^Y.length
  have HA : A=P++[W,64*N+1+4*(e*4^Y.length)] := o2PrefixSweep e _ _ _
  have Cut : A.take (A.length-1)=P++[W] := by
    rw [HA]
    simp only [List.length_append,List.length_cons,List.length_nil]
    rw [show P.length+2-1=P.length+1 by omega,List.take_append]
    simp [List.take_of_length_le]
  have BP : h452UniformDeposit (32*D) 2 (P++[W]) := by
    apply (h452UniformDepositAppend (32*D) 2 P [W]).2
    exact ⟨B,⟨O,by rw [Z] ; exact C,trivial⟩⟩
  change h452UniformDeposit (32*4^(j+15)) 2 ((A.take (A.length-1)).drop 2)
  rw [Cut]
  have T := h452UniformDepositDrop (32*D) 2 2 (P++[W]) BP
  have Eq : 32*4^(j+15)=(32*D)*4^2 := by dsimp only [D]; rw [Nat.mul_assoc,←Nat.pow_add]
  rw [Eq]
  exact T

theorem h452DepositBudgetToUniform {s k e : Nat} (A : List Nat)
    (K : k+e≤s) (H : dTwoFloorDepositBudget s A) :
    h452UniformDeposit k e A := by
  induction A generalizing s k with
  | nil => trivial
  | cons a A ih =>
    obtain ⟨O,Y,H⟩ := H
    exact ⟨O,by omega,ih (by omega) H⟩

theorem h452OldPeelRawUniform (j : Nat) (P Q : List Nat) (LP : P.length=j+12)
    (B : dTwoFloorDepositBudget (64*4^(j+13)-28) Q) :
    h452UniformDeposit (48*4^(j+13)-76250534) 2
      (debitPrefix (6+4*peelCharge 14 P.length) Q) := by
  let c := 6+4*peelCharge 14 P.length
  have E : c+2=16*4^(j+13) := by
    have N : 1≤(4:Nat)^P.length := Nat.one_le_pow _ _ (by decide)
    dsimp only [c]
    rw [peelCharge_formula,←show P.length+1=j+13 by omega,Nat.pow_succ]
    omega
  have M : c%2=0 := by dsimp only [c]; omega
  have K : (48*4^(j+13)-28)+c+2=64*4^(j+13)-28 := by omega
  have U := h452DebitPrefixBudgetGeometric c (48*4^(j+13)-28) Q M (by rwa [K])
  apply h452DepositBudgetToUniform _ _ U
  have L : (4:Nat)^13≤4^(j+13) := Nat.pow_le_pow_right (by decide) (by omega)
  have LP0 : 76250534≤48*(4:Nat)^13 := by decide
  omega

#print axioms h452OldPeelRawUniform
#print axioms h452OldPeelTailUniform
end BB6.H452
