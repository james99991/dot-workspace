import MixedUniformBudget
namespace BB6.H452
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem h452PrefixDepositSpend (s k : Nat) (A : List Nat) (K : k≤s)
    (H : dTwoFloorDepositBudget s A) (E : k%2=0) :
    dTwoFloorDepositBudget (s-k) (sweepOlderPrefix k A) := by
  induction A generalizing s k with
  | nil => trivial
  | cons a A ih =>
    obtain ⟨O,B,H⟩ := H
    change (a-k)%2=1 ∧ s-k+1≤a-k ∧
      dTwoFloorDepositBudget (4*(s-k)) (sweepOlderPrefix (4*k) A)
    have J : 4*(s-k)=4*s-4*k := by omega
    rw [J]
    exact ⟨by omega,by omega,ih (4*s) (4*k) (by omega) H (by omega)⟩

#print axioms h452PrefixDepositSpend
end BB6.H452
