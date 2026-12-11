import F321G12Determinant

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem residueTwoPositive {k q r d w z : Nat}
    (hk : k=3*q+1) (led : k*z=d*(q*q*r)+w)
    (small : d*r+9*w<k) (positive : 0<d*r) : False := by
  have P : (3*q)*(3*q)+2*k=k*k+1 := by
    rw [hk,Nat.mul_add (3*q+1) (3*q) 1,Nat.add_mul (3*q) 1 (3*q),Nat.mul_one,Nat.one_mul]
    omega
  have H : k*(9*z+2*(d*r))=k*(k*(d*r))+(d*r+9*w) := by
    calc
      _ = 9*(k*z)+(2*k)*(d*r) := by rw [Nat.mul_add]; ac_rfl
      _ = ((3*q)*(3*q)+2*k)*(d*r)+9*w := by
        rw [led,Nat.mul_add 9,Nat.add_mul]
        ac_rfl
      _ = _ := by
        rw [P,Nat.add_mul,Nat.one_mul]
        ac_rfl
  have E := congrArg (·%k) H
  change (k*(9*z+2*(d*r)))%k=(k*(k*(d*r))+(d*r+9*w))%k at E
  rw [Nat.mul_mod_right,Nat.add_mod (k*(k*(d*r))) (d*r+9*w) k,
    Nat.mul_mod_right,Nat.zero_add,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt small] at E
  omega

private theorem residueGap {k q r s d w z : Nat}
    (hk : k=3*q+1) (hq : q=r*s) (rp : 0<r) (sp : 0<s)
    (led : k*z=d*(q*r)+w) (small : 3*w+d<r) (positive : 0<w) : False := by
  let t := d/(3*s)
  let a := d%(3*s)
  have D : d=3*s*t+a := by
    dsimp [t,a]
    have V := Nat.mod_add_div d (3*s)
    omega
  have E1 : d*r+t=k*t+a*r := by
    rw [D,hk,hq,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    ac_rfl
  have E2 : k*(3*z)+d*r=k*(d*r)+3*w := by
    have H : k*(d*r)=3*(d*(q*r))+d*r := by
      rw [hk,Nat.add_mul,Nat.one_mul]
      have X : (3*q)*(d*r)=3*(d*(q*r)) := by ac_rfl
      rw [X]
    rw [H,show k*(3*z)=3*(k*z) by ac_rfl,led,Nat.mul_add]
    ac_rfl
  have H : k*(3*z+t)+a*r=k*(d*r)+(3*w+t) := by
    rw [Nat.mul_add,show k*(3*z)+k*t+a*r=k*(3*z)+(k*t+a*r) by ac_rfl,←E1,
      ←Nat.add_assoc,E2]
    ac_rfl
  have A : a*r<k := by
    have al : a<3*s := Nat.mod_lt _ (by omega)
    have t1 := Nat.mul_lt_mul_of_pos_right al rp
    rw [Nat.mul_assoc, Nat.mul_comm s r,←hq] at t1
    omega
  have B : 3*w+t<r := by
    have le : t≤d := Nat.div_le_self _ _
    omega
  have Kr : r≤k := by
    have M := Nat.mul_le_mul_left r (show 1≤s by omega)
    simp only [Nat.mul_one,←hq] at M
    omega
  have T := congrArg (·%k) H
  change (k*(3*z+t)+a*r)%k=(k*(d*r)+(3*w+t))%k at T
  simp only [Nat.add_mod (k*(3*z+t)) (a*r) k,Nat.add_mod (k*(d*r)) (3*w+t) k,
    Nat.mul_mod_right,Nat.zero_add,Nat.mod_eq_of_lt A,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le B Kr)] at T
  have T' : a*r=3*w+t := T
  by_cases az : a=0
  · rw [az,Nat.zero_mul] at T'
    have P : 0<3*w := Nat.mul_pos (by decide : 0<(3:Nat)) positive
    have Q : 0<3*w+t := Nat.lt_of_lt_of_le P (Nat.le_add_right _ _)
    exact (Nat.ne_of_gt Q) T'.symm
  · have R := Nat.mul_le_mul_right r (show 1≤a by omega)
    rw [Nat.one_mul,T'] at R
    exact (Nat.not_lt_of_ge R) B

private theorem olderWindowPower {n : Nat} (mn : 64≤n) :
    1000000000000*(n+1000)<2^n := by
  have L (i : Nat) : 1000000000000*(64+i+1000)<2^(64+i) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show 64+(i+1)=64+i+1 by omega,Nat.pow_succ]
      omega
  have T := L (n-64)
  rwa [show 64+(n-64)=n by omega] at T

/-- Two-exponent regime. The residues have the same sign,
and their sum is positive and below the moving modulus. -/
theorem nineG12OlderTwoScaleImpossible {h j g Z D : Nat}
    (hh : h=20892+32256*j)
    (hd : 0<D ∧ D<68719476736)
    (q2 : 2*g≤h) (big : h+36≤3*g)
    (led : 12684804112*((3*2^g+1)*Z)=
      D*2^h+9513796623*h+38054412336*g+313965297372) : False := by
  let q := 2^g
  let r := 2^(h-2*g)
  let k := 3*q+1
  let w := 9513796623*h+38054412336*g+313965297372
  have gm : 64≤g := by clear led; omega
  have Pw := olderWindowPower gm
  have Wsmall : 9*w<q := by
    apply Nat.lt_of_le_of_lt _ Pw
    dsimp [w]
    clear led hh Pw
    omega
  have Rsmall : D*r<q := by
    have V := Nat.pow_le_pow_right (by decide : 1≤(2:Nat))
      (show 36+(h-2*g)≤g by clear led; omega)
    rw [Nat.pow_add] at V
    change 68719476736*r≤q at V
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hd.2 (Nat.pow_pos (by decide))) V
  have Rpos : 0<D*r := Nat.mul_pos hd.1 (Nat.pow_pos (by decide))
  have p : 2^h=q*q*r := by
    dsimp [q,r]
    rw [←Nat.pow_add,←Nat.pow_add,show g+g+(h-2*g)=h by clear led; omega]
  have E : k*(12684804112*Z)=D*(q*q*r)+w := by
    rw [←p,show k*(12684804112*Z)=12684804112*(k*Z) by ac_rfl]
    dsimp only [k,q,w]
    simpa only [Nat.add_assoc] using led
  have qk : q+q≤k := by dsimp [k]; clear led E; omega
  have B := Nat.lt_of_lt_of_le (Nat.add_lt_add Rsmall Wsmall) qk
  exact residueTwoPositive (k:=k) (q:=q) (r:=r) (d:=D) (w:=w) (z:=12684804112*Z) rfl E B Rpos

/-- The gap around h/2 closes too. Divide D by 3*2^(2g-h)
before comparing the two reduced residues. -/
theorem nineG12OlderHalfGapImpossible {h j g Z D : Nat}
    (hh : h=20892+32256*j)
    (hd : D<68719476736)
    (gh : g<h) (low : h≤2*g) (high : 2*g<h+36)
    (led : 12684804112*((3*2^g+1)*Z)=
      D*2^h+9513796623*h+38054412336*g+313965297372) : False := by
  let q := 2^g
  let r := 2^(h-g)
  let s := 2^(2*g-h)
  let k := 3*q+1
  let w := 9513796623*h+38054412336*g+313965297372
  have gm : 64≤h-g := by clear led; omega
  have Pw := olderWindowPower gm
  have Wsmall : 3*w+D<r := by
    apply Nat.lt_of_le_of_lt _ Pw
    dsimp [w]
    clear led hh Pw
    omega
  have p : 2^h=q*r := by
    dsimp [q,r]
    rw [←Nat.pow_add,show g+(h-g)=h by clear led; omega]
  have qs : q=r*s := by
    dsimp [q,r,s]
    rw [←Nat.pow_add,show h-g+(2*g-h)=g by clear led; omega]
  have E : k*(12684804112*Z)=D*(q*r)+w := by
    rw [←p,show k*(12684804112*Z)=12684804112*(k*Z) by ac_rfl]
    dsimp only [k,q,w]
    simpa only [Nat.add_assoc] using led
  exact residueGap (k:=k) (q:=q) (r:=r) (s:=s) (d:=D) (w:=w) (z:=12684804112*Z)
    rfl qs (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) E Wsmall (by dsimp [w]; clear led E; omega)

/-- Combine the two-exponent obstruction, the half-gap, and
the single-exponent parity obstruction. The low-depth older
one-Far route of either phase now has 3g<h+36. -/
theorem nineG12OlderLowOneThirdBound {h j g b Z : Nat}
    (hh : h=20892+32256*j) (before : g<h)
    (bmod : (b+g)%8=2) (reach : CounterReach b 1)
    (led : 12684804112*((3*2^g+1)*Z)=
      25370689600*2^h+9513796623*h+38054412336*g+313965297372) :
    3*g<h+36 := by
  have P := nineG12OlderLowOneTailBound hh before bmod reach led
  apply Classical.byContradiction
  intro no
  have g3 : h+36≤3*g := by clear led; omega
  by_cases h2 : 2*g≤h
  · exact nineG12OlderTwoScaleImpossible hh (by decide : 0<(25370689600:Nat) ∧ 25370689600<68719476736) h2 g3 led
  · exact nineG12OlderHalfGapImpossible hh (by decide : (25370689600:Nat)<68719476736)
      before (by clear led; omega) P led

theorem nineG12OlderLowTwoThirdBound {h j g Z : Nat}
    (hh : h=20892+32256*j) (go : g%2=1) (before : g<h)
    (led : 12684804112*((3*2^g+1)*Z)=
      38055493712*2^h+9513796623*h+38054412336*g+313965297372) :
    3*g<h+36 := by
  have P := nineG12OlderLowTwoTailBound hh go before led
  apply Classical.byContradiction
  intro no
  have g3 : h+36≤3*g := by clear led; omega
  by_cases h2 : 2*g≤h
  · exact nineG12OlderTwoScaleImpossible hh (by decide : 0<(38055493712:Nat) ∧ 38055493712<68719476736) h2 g3 led
  · exact nineG12OlderHalfGapImpossible hh (by decide : (38055493712:Nat)<68719476736)
      before (by clear led; omega) P led

#print axioms nineG12OlderLowOneThirdBound
#print axioms nineG12OlderLowTwoThirdBound
end BB6.F321
