import F321G12TwoFar

set_option maxHeartbeats 350000
namespace BB6.F321

private theorem twoFarEvenResetNot6 {b : Nat} (b6 : b%16=6) :
    ¬ CounterReach b 2 :=
  noAuthenticEvenSecondOddValuation (k:=1) (q:=b/16) (by decide)
    (by change b+2=2*(4*(2*(b/16)+1)); omega)

/-- For a low-depth phase-two source, carry an odd moving
valuation back to the authentic reset; no fixed modulus is used. -/
theorem nineG12TwoFarLowTwoMovingValuation {h i b k g v y a q : Nat}
    (dep : i+2=h) (route : TwoFarSource b 2 i k g v y)
    (gEnough : 2*a+2≤g)
    (tag : v=h+k+g+13+2*(4^a*(2*q+1))) :
    ¬ CounterReach b 2 := by
  obtain ⟨_,Z,_,_,prod,_,_,mass⟩ := twoFarSourceCoordinates route
  obtain ⟨m,hm⟩ := scaleDvd (h:=g) (m:=2*a+2) gEnough
  have P : 2^g=(2*4^a)*(2*m) := by
    change 2^g=2^(2*a+2)*m at hm
    rw [hm,Nat.pow_add,Nat.pow_mul]
    change (4^a*4)*m=(2*4^a)*(2*m)
    calc
      _ = (4^a*(2*2))*m := rfl
      _ = _ := by ac_rfl
  have bForm : b+2=2^g*Z+2*(4^a*(2*q+1)) := by omega
  rw [P] at bForm
  have bExact : b+2=2*(4^a*(2*(q+m*Z)+1)) := by
    calc
      _ = (2*4^a)*(2*m)*Z+2*(4^a*(2*q+1)) := bForm
      _ = (2*4^a)*(2*(m*Z))+(2*4^a)*(2*q+1) := by ac_rfl
      _ = (2*4^a)*(2*(m*Z)+(2*q+1)) := (Nat.mul_add (2*4^a) (2*(m*Z)) (2*q+1)).symm
      _ = _ := by
        have I : 2*(m*Z)+(2*q+1)=2*(q+m*Z)+1 := by rw [Nat.mul_add]; ac_rfl
        rw [I,Nat.mul_assoc]
  exact noAuthenticEvenSecondOddValuation (by decide) bExact

private theorem twoFarOlderV16 {h j U p W v : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6) : v%16=6 := by
  have Ures := nineUres hh hu
  clear hu
  omega

private theorem twoFarLowTwoMod16 {h i b k g v y : Nat}
    (h16 : h%16=12) (dep : i+2=h) (v16 : v%16=6) (y16 : (y+3)%16=0)
    (mass : b+2+i+k+g+12=v+y) (cut : (k+g)%16=5) :
    b%16=6 := by omega

/-- Excludes one of the four mod-16 subclasses still present after the
basic mod-4 cut, whenever the final High block has length at least four. -/
theorem nineG12TwoFarLowTwoNoFive {h j i b k g v y p U W : Nat}
    (hh : h=20892+32256*j) (dep : i+2=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (route : TwoFarSource b 2 i k g v y)
    (glong : 4≤g) (cut : (k+g)%16=5) :
    ¬ CounterReach b 2 := by
  obtain ⟨_,Z,_,_,prod,_,_,mass⟩ := twoFarSourceCoordinates route
  obtain ⟨z,hz⟩ := scaleDvd (h:=g) (m:=4) glong
  change 2^g=16*z at hz
  have y16 : (y+3)%16=0 := by rw [prod,hz,Nat.mul_assoc,Nat.mul_mod_right]
  have h16 : h%16=12 := by clear hu pFrom; omega
  exact twoFarEvenResetNot6 (twoFarLowTwoMod16 h16 dep
    (twoFarOlderV16 hh hu pFrom pm) y16 mass cut)

#print axioms nineG12TwoFarLowTwoMovingValuation
#print axioms nineG12TwoFarLowTwoNoFive
end BB6.F321
