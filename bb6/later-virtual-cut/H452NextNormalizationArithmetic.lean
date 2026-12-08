import Lean
namespace BB6.H452
set_option exponentiation.threshold 4096

/-- An inherited right wall can pay the first sweep and both restarts.
The inequalities keep the natural-number subtraction from truncating. -/
theorem h452LateInheritedThree (k i w : Nat)
    (H : (192*4^k-4)*4^i+2≤w) :
    let first := w-(64*4^k-4)*4^i
    128*4^(k+i)+2≤first ∧
    first-64*4^(k+i)-64*4^(k+i)=w-(192*4^k-4)*4^i := by
  intro first
  have P : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
  have E : (192*4^k-4)*4^i=(64*4^k-4)*4^i+128*4^(k+i) := by
    have X : (192:Nat)*4^k-4=(64*4^k-4)+128*4^k := by omega
    rw [X,Nat.add_mul,Nat.mul_assoc,←Nat.pow_add]
  rw [E] at H ⊢
  dsimp only [first]
  omega

/-- A wall deposited during the first sweep ages in both restarts. -/
theorem h452LateDepositThree (age w : Nat)
    (H : 192*4^age-2≤w) :
    let first := w-(64*4^age-4)
    128*4^age+2≤first ∧ first-64*4^age-64*4^age=w-(192*4^age-4) := by
  intro first
  have P : 1≤(4:Nat)^age := Nat.one_le_pow _ _ (by decide)
  dsimp only [first]
  omega

/-- The terminal payer becomes the first wall of the first reversal.
Its threshold is different because the two sweep debits accumulate there. -/
theorem h452LateTerminalFirst (k r w : Nat) (R : 1≤r)
    (H : 4^r+16*4^(r+k)+2≤w) :
    32*4^(r+k)+2≤w+(64*4^k-4)*4^(r-1) := by
  have E : (64*4^k-4)*4^(r-1)=16*4^(r+k)-4^r := by
    rw [Nat.sub_mul,Nat.mul_assoc,←Nat.pow_add,
      show k+(r-1)=(r+k)-1 by omega]
    have X : 4^(r+k)=4^(r+k-1)*4 := by
      calc
        (4:Nat)^(r+k) = 4^(r+k-1+1) := congrArg (fun n : Nat => (4:Nat)^n) (by omega)
        _ = _ := Nat.pow_succ ..
    have Y : 4^r=4^(r-1)*4 := by
      calc
        (4:Nat)^r = 4^(r-1+1) := congrArg (fun n : Nat => (4:Nat)^n) (by omega)
        _ = _ := Nat.pow_succ ..
    rw [X,Y,show (64:Nat)*4^(r+k-1)=16*(4^(r+k-1)*4) by
      calc
        _ = (16*4)*4^(r+k-1) := rfl
        _ = _ := by ac_rfl,
      Nat.mul_comm 4 (4^(r-1))]
  rw [E]
  omega

/-- Two restart front maps compose to the W2 branch. The first restart
cannot normalize early under the same first-entrance reserve. -/
theorem h452LateRestartFront (m a : Nat) (A : 1≤a) (H : 32*a+2≤m) :
    let m₂ := 64*a+2
    let n₂ := m-16*a
    let m₃ := 64*(4*a)+2
    let n₃ := m₂-16*(4*a)
    4≤n₂ ∧ n₃=2 ∧ m₃-2=256*a ∧ n₂-16*a-1=m-32*a-1 ∧ 1≤m-32*a-1 := by
  dsimp
  omega

theorem h452LateTailAnchors (u b : Nat) (U : 52≤u) (B : 14≤b) :
    4≤u-16-16-16 ∧ 2≤b-4-4-4 ∧ b-4-4-4=b-12 := by omega

#print axioms h452LateInheritedThree
#print axioms h452LateDepositThree
#print axioms h452LateTerminalFirst
#print axioms h452LateRestartFront
#print axioms h452LateTailAnchors
end BB6.H452
