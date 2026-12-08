import MixedZeroPrefix
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def h452UniformDeposit (q e : Nat) : List Nat → Prop
  | [] => True
  | a::A => a%2=1 ∧ q+e+1≤a ∧ h452UniformDeposit (4*q) e A

theorem h452UniformSpend (s k e : Nat) (A : List Nat) (K : k≤s)
    (H : h452UniformDeposit s e A) (E : k%2=0) :
    h452UniformDeposit (s-k) e (sweepOlderPrefix k A) := by
  induction A generalizing s k with
  | nil => trivial
  | cons a A ih =>
    obtain ⟨O,B,H⟩ := H
    change (a-k)%2=1 ∧ s-k+e+1≤a-k ∧
      h452UniformDeposit (4*(s-k)) e (sweepOlderPrefix (4*k) A)
    rw [show 4*(s-k)=4*s-4*k by omega]
    exact ⟨by omega,by omega,ih (4*s) (4*k) (by omega) H (by omega)⟩

theorem h452UniformAll (s e : Nat) (A : List Nat) (H : h452UniformDeposit s e A) :
    ∀ x∈A, x%2=1 ∧ s+e+1≤x := by
  induction A generalizing s with
  | nil => simp
  | cons a A ih =>
    obtain ⟨O,B,H⟩ := H
    intro x h
    rcases List.mem_cons.mp h with Y|Y
    · exact Y.symm ▸ ⟨O,B⟩
    · have R := ih (4*s) H x Y
      exact ⟨R.1,by omega⟩

theorem h452UniformSnoc (q e a : Nat) (A : List Nat)
    (H : h452UniformDeposit q e (A++[a])) :
    h452UniformDeposit q e A ∧ a%2=1 ∧ q*4^A.length+e+1≤a := by
  induction A generalizing q with
  | nil =>
    have H0 : a%2=1 ∧ q+e+1≤a ∧ True := H
    exact ⟨trivial,H0.1,by simpa using H0.2.1⟩
  | cons b A ih =>
    obtain ⟨O,V,H⟩ := H
    obtain ⟨U,P,Q⟩ := ih (4*q) H
    refine ⟨⟨O,V,U⟩,P,?_⟩
    simpa only [List.length_cons,Nat.pow_succ,show q*(4^A.length*4)=(4*q)*4^A.length by ac_rfl] using Q

def h452UniformDesc (q e : Nat) : List Nat → Prop
  | [] => True
  | a::A => a%2=1 ∧ q*4^A.length+e+1≤a ∧ h452UniformDesc q e A

theorem h452UniformReverse (q e : Nat) (A : List Nat)
    (H : h452UniformDeposit q e A.reverse) : h452UniformDesc q e A := by
  induction A with
  | nil => trivial
  | cons a A ih =>
    rw [List.reverse_cons] at H
    obtain ⟨P,O,B⟩ := h452UniformSnoc q e a A.reverse H
    rw [List.length_reverse] at B
    exact ⟨O,B,ih P⟩

#print axioms h452UniformSpend
#print axioms h452UniformReverse
end BB6.H452
