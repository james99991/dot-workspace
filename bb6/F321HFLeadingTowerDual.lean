import F321HFLeadingTower

set_option maxHeartbeats 600000
namespace BB6.F321

private theorem towerPowerDifference {K C : Int} (q : Nat) :
    ∃ j : Int, (K+C)^q=C^q+K*j := by
  induction q with
  | zero => exact ⟨0,by simp⟩
  | succ q ih =>
    obtain ⟨j,J⟩ := ih
    refine ⟨C^q+(K+C)*j,?_⟩
    rw [Int.pow_succ,Int.pow_succ,J]
    grind

theorem towerComplementDividends {h w : Nat} {C D W z : Int}
    (wp : 0<w) (ledger : ((2:Int)^w-C)*z=D*2^h+W) :
    let K := (2:Int)^w-C
    let A := D*C^(h/w)
    let u := (2:Int)^(h%w)
    let v := (2:Int)^(w-h%w)
    u*v=K+C ∧ K∣A*u+W ∧ K∣A*C+W*v := by
  dsimp only
  let K := (2:Int)^w-C
  let q := h/w
  let r := h%w
  let A := D*C^q
  let u := (2:Int)^r
  let v := (2:Int)^(w-r)
  change u*v=K+C ∧ K∣A*u+W ∧ K∣A*C+W*v
  have rw' : r≤w := Nat.le_of_lt (Nat.mod_lt h wp)
  have hw : w=r+(w-r) := by omega
  have hh : h=w*q+r := (Nat.div_add_mod h w).symm
  have P : K+C=(2:Int)^w := by dsimp [K]; omega
  have M : u*v=K+C := by
    rw [P]; dsimp [u,v]
    rw [←Int.pow_add,←hw]
  refine ⟨M,?_⟩
  obtain ⟨j,J⟩ := towerPowerDifference (K:=K) (C:=C) q
  have J' : (2:Int)^h=(C^q+K*j)*u := by
    conv => lhs; rw [hh,Int.pow_add,Int.pow_mul,←P,J]
  change K*z=D*2^h+W at ledger
  rw [J'] at ledger
  have F : A*u+W=K*(z-D*j*u) := by
    dsimp [A]
    grind
  refine ⟨⟨z-D*j*u,F⟩,⟨(z-D*j*u)*v-A,?_⟩⟩
  grind

private theorem towerMultipleAbs {K z B : Int} (kp : 0<K)
    (div : K∣z) (nz : z≠0) (lo : -B≤z) (hi : z≤B) : K≤B := by
  obtain ⟨b,hb⟩ := div
  have bn : b≠0 := by intro e; subst b; simp [hb] at nz
  rcases (show b≤ -1 ∨ 1≤b by omega) with hn|hp
  · have L := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt kp)
    rw [Int.mul_neg,Int.mul_one,←hb] at L
    omega
  · have L := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt kp)
    rw [Int.mul_one,←hb] at L
    omega

/-- Both complementary dividends are multiples of K. If neither
is zero, their size yields a cut uniform over the binary remainder. -/
theorem towerDualSize {K A B C W u v : Int}
    (kp : 0<K) (ap : 0≤A) (cp : 0≤C) (up : 0<u) (vp : 0<v)
    (wlo : -B≤W) (whi : W≤B) (uv : u*v=K+C)
    (d₁ : K∣A*u+W) (d₂ : K∣A*C+W*v)
    (n₁ : A*u+W≠0) (n₂ : A*C+W*v≠0) :
    K≤C ∨ K≤2*B ∨ K≤2*(A*C) ∨ K≤8*(A*B) := by
  by_cases kC : K≤C
  · exact Or.inl kC
  by_cases kB : K≤2*B
  · exact Or.inr (Or.inl kB)
  by_cases kAC : K≤2*(A*C)
  · exact Or.inr (Or.inr (Or.inl kAC))
  refine Or.inr (Or.inr (Or.inr ?_))
  have au : 0≤A*u := Int.mul_nonneg ap (Int.le_of_lt up)
  have ac : 0≤A*C := Int.mul_nonneg ap cp
  have wl := Int.mul_le_mul_of_nonneg_right wlo (Int.le_of_lt vp)
  have wh := Int.mul_le_mul_of_nonneg_right whi (Int.le_of_lt vp)
  rw [Int.neg_mul] at wl
  have L := towerMultipleAbs kp d₁ n₁ (B:=A*u+B) (by omega) (by omega)
  have R := towerMultipleAbs kp d₂ n₂ (B:=A*C+B*v) (by omega) (by omega)
  have L' : K≤2*A*u := by
    have E : 2*A*u=2*(A*u) := Int.mul_assoc ..
    omega
  have R' : K≤2*B*v := by
    have E : 2*B*v=2*(B*v) := Int.mul_assoc ..
    omega
  have M := Int.mul_le_mul L' R' (Int.le_of_lt kp) (by omega)
  have F : (2*A*u)*(2*B*v)=4*(A*B)*(K+C) := by rw [←uv]; grind
  rw [F] at M
  have AB : 0≤A*B := Int.mul_nonneg ap (by omega)
  have P := Int.mul_le_mul_of_nonneg_left (show K+C≤2*K by omega)
    (show 0≤4*(A*B) by omega)
  have G : 4*(A*B)*(2*K)=(8*(A*B))*K := by grind
  rw [G] at P
  exact Int.le_of_mul_le_mul_right (Int.le_trans M P) kp

theorem complementaryPowModThree (n : Nat) :
    (2:Int)^n%3=(if n%2=0 then 1 else 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_emod,ih]
    by_cases h : n%2=0
    · have h' : (n+1)%2≠0 := by omega
      simp [h,h']
    · have h' : (n+1)%2=0 := by omega
      simp [h,h']

/-- If C is zero mod three and the constant is not, neither of
the two reduced multiples can disappear by cancellation. The
quotient-zero case uses the positive physical ledger witness. -/
theorem towerComplementNonzero {h w : Nat} {C D W z : Int}
    (_wp : 0<w) (kp : 0<(2:Int)^w-C) (zp : 0<z)
    (C3 : C%3=0) (W3 : W%3≠0)
    (ledger : ((2:Int)^w-C)*z=D*2^h+W) :
    let A := D*C^(h/w)
    A*(2:Int)^(h%w)+W≠0 ∧ A*C+W*(2:Int)^(w-h%w)≠0 := by
  let A := D*C^(h/w)
  change A*(2:Int)^(h%w)+W≠0 ∧ A*C+W*(2:Int)^(w-h%w)≠0
  have P : (A*C)%3=0 := by rw [Int.mul_emod,C3,Int.mul_zero]; decide
  constructor
  · intro E
    by_cases H : h/w=0
    · have R : h%w=h := by
        have M := Nat.div_add_mod h w
        rw [H,Nat.mul_zero,Nat.zero_add] at M
        exact M
      dsimp [A] at E
      rw [H,Int.pow_zero,Int.mul_one,R,←ledger] at E
      have Q := Int.mul_pos kp zp
      omega
    · have G : h/w=(h/w-1)+1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero H)).symm
      have A3 : A%3=0 := by
        dsimp [A]
        rw [G,Int.pow_succ,Int.mul_emod D _,Int.mul_emod (C^(h/w-1)) C,C3]
        simp
      have X : (A*(2:Int)^(h%w))%3=0 := by
        rw [Int.mul_emod,A3,Int.zero_mul]; decide
      have q := congrArg (·%3) E
      rw [Int.add_emod,X,Int.zero_add,Int.emod_emod] at q
      exact W3 q
  · intro E
    have H := congrArg (·%3) E
    rw [Int.add_emod,P,Int.zero_add,Int.emod_emod,Int.mul_emod W _,complementaryPowModThree] at H
    have R : W%3=1 ∨ W%3=2 := by
      have lo := Int.emod_nonneg W (by decide : (3:Int)≠0)
      have hi := Int.emod_lt_of_pos W (by decide : (0:Int)<3)
      omega
    rcases R with R|R <;> by_cases he : (w-h%w)%2=0 <;> simp [R,he] at H

#print axioms towerComplementNonzero
#print axioms towerComplementDividends
#print axioms towerDualSize
end BB6.F321
