import H452NextUpperBudgetSeed
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

/-- Stored-width cancellation across inherited cuts and strip, after
identifying the four machine boundary reads. -/
theorem h452GapRawProtectedAffine (j i raw cS cut slot va : Nat)
    (Q : 64*4^(j+17+i)+7≤raw) (Odd : raw%2=1)
    (C : cS=raw-((32*4^(j+13)-76250534)*4^(i+4)-2))
    (A : cut=cS-28*4^(j+17+i))
    (U : slot=(cut-4*4^(j+17+i)-3)/2)
    (V : va=2*(slot-1)+5-17179869184*4^i) :
    va=2340267520*4^i+(raw-64*4^(j+17+i))+2 := by
  let D := (4:Nat)^(j+17+i)
  let Z := (4:Nat)^i
  have E : 32*4^(j+13)*4^(i+4)=32*D := by
    rw [Nat.mul_assoc,←Nat.pow_add,show j+13+(i+4)=j+17+i by omega]
  have F : 76250534*4^(i+4)=19520136704*Z := by
    dsimp only [Z]
    rw [Nat.pow_add,Nat.mul_comm (4^i),←Nat.mul_assoc]
  have P : 1≤Z := Nat.one_le_pow _ _ (by decide)
  have PE : 19520136704*Z+2≤32*D := by
    have M : (4:Nat)^17*Z≤D := by
      dsimp only [D,Z]
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have R : (19520136704:Nat)+2≤32*4^17 := by decide +kernel
    have V := Nat.mul_le_mul_right Z R
    rw [Nat.add_mul,Nat.mul_assoc] at V
    omega
  rw [Nat.sub_mul,E,F] at C
  have E0 : 4^i=Z := rfl
  change 64*D+7≤raw at Q
  change cut=cS-28*D at A
  change slot=(cut-4*D-3)/2 at U
  rw [E0] at V
  change va=2340267520*Z+(raw-64*D)+2
  omega

theorem h452GapRawProtectedCredit (j i raw va : Nat)
    (Q : 128*4^(j+17+i)-1≤raw)
    (A : va=2340267520*4^i+(raw-64*4^(j+17+i))+2) :
    2340267520*4^i+3074958752*4^(i+2)+1≤va := by
  have L : (4:Nat)^17*4^i≤4^(j+17+i) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have C : (3074958752:Nat)*16≤64*4^17 := by decide +kernel
  have E := Nat.mul_le_mul_right ((4:Nat)^i) C
  rw [Nat.mul_assoc 64] at E
  rw [A,Nat.pow_add,show (4:Nat)^2=16 by decide,←Nat.mul_assoc]
  omega

#print axioms h452GapRawProtectedAffine
#print axioms h452GapRawProtectedCredit
end BB6.H452
