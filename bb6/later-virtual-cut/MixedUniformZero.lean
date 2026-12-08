import MixedUniformBudget
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def h452O2UniformWrites (r e : Nat) : Nat → List Nat → Prop
  | _,[] => True
  | p,q::qs =>
    postPeelO2Reserve qs.length+r*4^qs.length+e+1≤2*p+3 ∧ h452O2UniformWrites r e q qs

theorem h452O2UniformPrefixPay (r e p : Nat) (ps P : List Nat)
    (B : h452UniformDeposit (postPeelO2Reserve ps.length+r*4^ps.length) e P)
    (D : h452O2UniformWrites r e p ps) :
    h452UniformDeposit r e (h452O2Prefix p ps P) := by
  induction ps generalizing p P with
  | nil => simpa [h452O2Prefix,postPeelO2Reserve] using B
  | cons q qs ih =>
    let k := postPeelO2Reserve qs.length+r*4^qs.length
    have D0 : postPeelO2Reserve (q::qs).length+r*4^(q::qs).length=6+4*k := by
      simp only [k,List.length_cons,postPeelO2Reserve,Nat.pow_succ,Nat.mul_add]
      rw [show r*(4^qs.length*4)=4*(r*4^qs.length) by ac_rfl]
      omega
    obtain ⟨HD,HQ⟩ := D
    rw [D0] at B
    have C := h452UniformSpend (6+4*k) 6 e P (by omega) B (by decide)
    have E : 6+4*k-6=4*k := by omega
    rw [E] at C
    exact ih q ((2*p+3)::sweepOlderPrefix 6 P) ⟨by omega,HD,C⟩ HQ

theorem h452O2UniformWritesOfDepth (r e v w : Nat) (U : List Nat)
    (B : h452UniformDesc (r+2) e (v::U)) :
    h452O2UniformWrites r e ((v-5)/2) (dTwoPostPeelSlots (U++[w])) := by
  induction U generalizing v with
  | nil =>
    obtain ⟨E,V,B0⟩ := B
    change postPeelO2Reserve 0+r*4^0+e+1≤2*((v-5)/2)+3 ∧ True
    simp only [postPeelO2Reserve,Nat.pow_zero,Nat.mul_one,Nat.zero_add]
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at V
    refine ⟨?_,trivial⟩
    by_cases H : 5≤v
    · have E' : 2*((v-5)/2)+3=v-2 := by omega
      rw [E']
      omega
    · omega
  | cons u U ih =>
    obtain ⟨E,V,B0⟩ := B
    let k := (dTwoPostPeelSlots (U++[w])).length
    change postPeelO2Reserve k+r*4^k+e+1≤2*((v-5)/2)+3 ∧
      h452O2UniformWrites r e ((u-5)/2) (dTwoPostPeelSlots (U++[w]))
    refine ⟨?_,ih u B0⟩
    have L : k=U.length+1 := by simp [k]
    change (r+2)*4^(U.length+1)+e+1≤v at V
    rw [←L] at V
    have G := postPeelO2ReserveClosed k
    rw [Nat.add_mul] at V
    have Z : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
    omega

theorem h452PostPeelUniformPrefixSpare (r e u v w : Nat) (U : List Nat)
    (B : h452UniformDesc (r+2) e (u::v::U)) :
    let S := dTwoPostPeelSlots (U++[w])
    h452UniformDeposit r e (h452O2Prefix ((v-5)/2) S [u]) := by
  let S := dTwoPostPeelSlots (U++[w])
  have L : S.length=U.length+1 := by simp [S]
  let k := postPeelO2Reserve S.length+r*4^S.length
  have K : k+2=(r+2)*4^S.length := by
    have E := postPeelO2ReserveClosed S.length
    dsimp [k]
    rw [Nat.add_mul]
    omega
  obtain ⟨Odd,N,B⟩ := B
  change (r+2)*4^(U.length+1)+e+1≤u at N
  rw [←L,←K] at N
  apply h452O2UniformPrefixPay r e ((v-5)/2) S [u]
  · change u%2=1 ∧ k+e+1≤u ∧ True
    exact ⟨Odd,by omega,trivial⟩
  · exact h452O2UniformWritesOfDepth r e v w U B

#print axioms h452PostPeelUniformPrefixSpare
end BB6.H452
