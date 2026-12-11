import F321PhaseTwoConnector

namespace BB6.F321
set_option maxHeartbeats 1500000

private theorem armGrow (k V : Nat) (hv : 3≤V) :
    V+6*k≤4^k*V := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm]
    omega

/-- Above-reset High reconstruction from both endpoints. -/
private theorem highArmReach {a d q p : Nat} (hr : CounterReach p q)
    (hd : d=2*q+3) (ha : p=a+q+2) : CounterReach a d := by
  have H : step p q=some (a,d) := by
    unfold step
    rw [ite_eq_left (by omega)]
    congr 2 <;> omega
  exact .next hr H

/-- The nonzero base-four digit of N=(U+31)/4+9t is already
restricted by the authentic odd source. -/
theorem armNineteenValuationNecessary {U z N ell V : Nat}
    (hr : CounterReach (U+z) z) (hu : U%4=1) (hz : z%24=19)
    (hN : 4*N=U+(3*z+5)/2) (hv : N=4^ell*V) (ho : V%2=1) :
    (V+2*(ell+1))%4=3 := by
  rcases inverseAboveReset hr (by omega) with ⟨_,hH⟩ | ⟨hF,_,_⟩
  · let e := (z-3)/2
    let b := U+z+e+2
    change CounterReach b e at hH
    have H : b+2=4^(ell+1)*V := by
      have hh : 4^(ell+1)*V=4*(4^ell*V) := by rw [Nat.pow_succ]; ac_rfl
      rw [hh,← hv]
      dsimp [b,e]
      omega
    have hc := evenAboveResetOddSource hH (by dsimp [e]; omega)
      (by dsimp [e]; omega) H ho
    dsimp [b,e] at hc
    omega
  · omega

/-- A maximal four-adic factorization must leave an odd part at
least three. This justifies discarding all the other cases before
applying the equivalence. -/
theorem armNineteenMaximalOddPart {U z N ell V : Nat}
    (hr : CounterReach (U+z) z) (hu : U%4=1) (hz : z%24=19)
    (hN : 4*N=U+(3*z+5)/2) (hv : N=4^ell*V) (hm : V%4≠0) :
    3≤V ∧ V%2=1 := by
  rcases inverseAboveReset hr (by omega) with ⟨_,hH⟩ | ⟨hF,_,_⟩
  · let e := (z-3)/2
    let b := U+z+e+2
    change CounterReach b e at hH
    have H : b+2=4^(ell+1)*V := by
      have hh : 4^(ell+1)*V=4*(4^ell*V) := by rw [Nat.pow_succ]; ac_rfl
      rw [hh,← hv]
      dsimp [b,e]
      omega
    by_cases h : V%2=0
    · have hV : V=2*(2*(V/4)+1) := by omega
      rw [hV] at H
      have H' : b+2=2*(4^(ell+1)*(2*(V/4)+1)) := H.trans (by ac_rfl)
      exact False.elim (noAuthenticEvenSecondOddValuation
        (by dsimp [e]; omega) H' hH)
    · obtain ⟨x,_,_,hx,_⟩ := peelFarTower (ell+1) hH
        (by dsimp [e]; omega) (by dsimp [e]; omega) H
      omega
  · omega

/-- Joint ancestry on the z=19 arm. The declared exponent is
maximal because V is odd. The previous pair ps=(V+q,q) is unique.
When the digit test is satisfied, the backward H–Far tower–H route
is both necessary and sufficient for authentic reachability. -/
theorem armNineteenIff {U z N ell V : Nat}
    (hu : U%4=1) (hz : z%24=19)
    (hN : 4*N=U+(3*z+5)/2) (hv : N=4^ell*V)
    (ho : V%2=1) (hl : 3≤V) :
    let w := U+2*z+1-V-6*(ell+1)
    let q := (w-3)/2
    CounterReach (U+z) z ↔
      (V+2*(ell+1))%4=3 ∧ CounterReach (V+q) q := by
  let e := (z-3)/2
  let b := U+z+e+2
  let w := U+2*z+1-V-6*(ell+1)
  let q := (w-3)/2
  have hbe : b+e=U+2*z-1 := by dsimp [b,e]; omega
  have hbe2 : b+e+2=U+2*z+1 := by omega
  have H : b+2=4^(ell+1)*V := by
    have hh : 4^(ell+1)*V=4*(4^ell*V) := by rw [Nat.pow_succ]; ac_rfl
    rw [hh,← hv]
    dsimp [b,e]
    omega
  have grow := armGrow (ell+1) V hl
  rw [← H] at grow
  have hw : w+V+6*(ell+1)=b+e+2 := by dsimp [w]; omega
  have hwpos : 2<w := by
    have he : 2<e := by dsimp [e]; omega
    omega
  have hwe : w%2=1 := by dsimp [e,b] at hw; omega
  have hq : w=2*q+3 := by dsimp [q]; omega
  have hV : V-2+2=V := by omega
  change _ ↔ (V+2*(ell+1))%4=3 ∧ CounterReach (V+q) q
  constructor
  · intro hr
    have hdigit := armNineteenValuationNecessary hr hu hz hN hv ho
    refine ⟨hdigit,?_⟩
    rcases inverseAboveReset hr (by omega) with ⟨_,hH⟩ | ⟨hF,_,_⟩
    · change CounterReach b e at hH
      obtain ⟨x,y,hxy,hX,hY⟩ := peelFarTower (ell+1) hH
        (by dsimp [e]; omega) (by dsimp [e]; omega) H
      have hx : x=V-2 := by omega
      have hy : y=w := by omega
      rw [hx,hy] at hxy
      rcases inverseAboveReset hxy hwpos with ⟨_,ht⟩ | ⟨ht,_,_⟩
      · change CounterReach (V-2+q+2) q at ht
        have he : V-2+q+2=V+q := by omega
        rwa [he] at ht
      · omega
    · omega
  · rintro ⟨_,hr⟩
    have hfirst : CounterReach (V-2) w := highArmReach hr hq (by omega)
    have hfar : CounterReach b e :=
      farTowerReach (ell+1) hfirst (by dsimp [e]; omega) (by rw [hV]; exact H) (by omega)
    exact highArmReach hfar (by dsimp [e]; omega) (by rfl)

/-- Exact progression specialization: at even valuation depth digit 1
is allowed; at odd depth digit 3 is allowed. -/
theorem armNineteenDigit {ell V : Nat} :
    (V+2*(ell+1))%4=3 ↔ V%4=1+2*(ell%2) := by omega

/-- Part of the complementary z=13 arm: its High branch is impossible
for positive t divisible by four. Far is still a live alternative. -/
theorem armThirteenNoHigh {U t : Nat} (hu : U%8=1) (ht : 0<t) (ht4 : t%4=0) :
    ¬ CounterReach (U+20+36*t) (5+12*t) := by
  intro hr
  rcases inverseAboveReset hr (by omega) with ⟨_,hH⟩ | ⟨hF,_,_⟩
  · have hh : (5+12*t-3)/2=1+6*t := by omega
    rw [hh] at hH
    have ha : U+20+36*t+(1+6*t)+2=U+23+42*t := by omega
    rw [ha] at hH
    rcases inverseAboveReset hH (by omega) with ⟨_,hH2⟩ | ⟨hF,_,_⟩
    · have hp : (1+6*t-3)/2=3*t-1 := by omega
      rw [hp] at hH2
      have T := authenticOddFirstModFour hH2 (by omega)
      omega
    · omega
  · omega

/-- The surviving branch of that subprogression is exactly Far. -/
theorem armThirteenForcedFar {U t : Nat} (hu : U%8=1) (ht : 0<t) (ht4 : t%4=0) :
    let z := 13+24*t
    let x := (U+z-6)/4
    CounterReach (U+z) z ↔ CounterReach x (z+3*x) := by
  let z := 13+24*t
  let x := (U+z-6)/4
  change CounterReach (U+z) z ↔ CounterReach x (z+3*x)
  have hg : 2<z := by dsimp [z]; omega
  have he : U+z=4*x+6 := by dsimp [z,x]; omega
  constructor
  · intro hr
    rcases inverseAboveReset hr hg with ⟨_,hH⟩ | ⟨_,_,hF⟩
    · have hD : (z-3)/2=5+12*t := by dsimp [z]; omega
      rw [hD] at hH
      have hA : U+z+(5+12*t)+2=U+20+36*t := by dsimp [z]; omega
      rw [hA] at hH
      exact False.elim (armThirteenNoHigh hu ht ht4 hH)
    · exact hF
  · intro hr
    exact farTowerReach 1 hr (by omega) (by simp; omega) (by omega)

/-- A smaller 13-arm subprogression has two forced inverse Far
moves, rather than one. The intermediate inverse High fails the
same odd-source residue test as the 19 arm. -/
theorem armThirteenSecondForcedFar {U t : Nat} (hu : U%128=17) (ht : t%16=4) :
    let z := 13+24*t
    let x := (U+z-6)/4
    let y := z+3*x
    let X := (x-6)/4
    CounterReach (U+z) z ↔ CounterReach X (y+3*X) := by
  let z := 13+24*t
  let x := (U+z-6)/4
  let y := z+3*x
  let X := (x-6)/4
  have H := armThirteenForcedFar (U:=U) (t:=t) (by omega) (by omega) (by omega)
  change CounterReach (U+z) z ↔ CounterReach x y at H
  change _ ↔ CounterReach X (y+3*X)
  rw [H]
  have hx : x%32=30 := by dsimp [x,z]; omega
  have hy : y%32=7 := by
    have hz : z%32=13 := by dsimp [z]; omega
    dsimp [y]
    omega
  constructor
  · intro h
    rcases inverseAboveReset h (by omega) with ⟨_,hH⟩ | ⟨_,_,hF⟩
    · let e := (y-3)/2
      let b := x+e+2
      change CounterReach b e at hH
      have de : e%16=2 := by dsimp [e]; omega
      have dl : 2<e := by
        have hyl : 7+32≤y := by dsimp [y,z]; omega
        dsimp [e]
        omega
      have bv : (b+2)%16=4 := by dsimp [b]; omega
      have bsum : (b+e)%4=0 := by dsimp [b]; omega
      have E := evenAboveResetOddSource (k:=1) (U:=(b+2)/4) hH dl
        (by omega) (by simp; omega) (by omega)
      omega
    · exact hF
  · intro h
    have eq : x=4*X+6 := by dsimp [X]; omega
    exact farTowerReach 1 h (by omega) (by simp; omega) (by omega)

/-- Stronger low residue of U for the entire previously prepared
H^(20892+32256i) F^3 H^9 progression, not just sampled members. -/
theorem phaseTwoFamilyNineOddPartMod128 {a h B i : Nat}
    (hh : h=20892+32256*i)
    (hB : 64513*B=5115*2^h+18405)
    (ha : a+h+7=B+5*2^h) :
    a+2=4*((a+2)/4) ∧ ((a+2)/4)%128=17 := by
  have P : 512 ∣ 2^h := by
    refine ⟨2^(h-9),?_⟩
    have H : h=9+(h-9) := by omega
    calc
      2^h = 2^(9+(h-9)) := congrArg (fun t : Nat => (2:Nat)^t) H
      _ = 512*2^(h-9) := by rw [Nat.pow_add, show (2:Nat)^9=512 from rfl]
  obtain ⟨t,ht⟩ := P
  have hr : B%512=485 := by
    clear hh ha
    omega
  have hrem : h%512=412 := by
    clear hB ha hr ht
    omega
  clear hB hh
  omega

#print axioms armNineteenValuationNecessary
#print axioms armNineteenMaximalOddPart
#print axioms armNineteenIff
#print axioms armNineteenDigit
#print axioms armThirteenNoHigh
#print axioms armThirteenForcedFar
#print axioms armThirteenSecondForcedFar
#print axioms phaseTwoFamilyNineOddPartMod128
end BB6.F321
