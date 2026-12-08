import MixedShortPrefixUniform
namespace BB6.H452
set_option maxHeartbeats 600000
theorem h452UniformDebitPrefix (j s e : Nat) (A : List Nat)
    (J : j%2=0) (B : h452UniformDeposit (s+j+2) e A) :
    h452UniformDeposit s e (debitPrefix j A) := by
  induction A generalizing j s with
  | nil => trivial
  | cons a A ih =>
    change a%2=1 ∧ s+j+2+e+1≤a ∧ h452UniformDeposit (4*(s+j+2)) e A at B
    change (a-j)%2=1 ∧ s+e+1≤a-j ∧
      h452UniformDeposit (4*s) e (debitPrefix (6+4*j) A)
    refine ⟨by omega,by omega,ih _ _ (by omega) ?_⟩
    rw [show 4*s+(6+4*j)+2=4*(s+j+2) by omega]
    exact B.2.2
#print axioms h452UniformDebitPrefix
end BB6.H452
