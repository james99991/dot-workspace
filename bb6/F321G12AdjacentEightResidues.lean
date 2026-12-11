import F321G12AdjacentEightOneFar

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem eightOriginalU128 {h j U : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h) :
    U%128=17 := by
  have H : h%512=412 := by clear hu; omega
  have E := congrArg (·%512) hu
  change (258052*U+64513*h+304160)%512=(327680*2^h)%512 at E
  rw [Nat.add_mod (258052*U+64513*h) 304160,
    Nat.add_mod (258052*U) (64513*h),Nat.mul_mod 258052 U,
    Nat.mul_mod 64513 h,Nat.mul_mod 327680 (2^h),H] at E
  simp only [show (258052:Nat)%512=4 by decide,
    show (64513:Nat)%512*412%512=412 by decide,
    show (304160:Nat)%512=32 by decide,
    show (327680:Nat)%512=0 by decide,Nat.zero_mul,Nat.zero_mod] at E
  clear hu H hh
  omega

private theorem eightOriginalMiddleShift32 {h j p v U W : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6) : (v+2)%32=24 := by
  have Ur := eightOriginalU128 hh hu
  have Hr : h%128=28 := by clear hu pFrom; omega
  clear hu hh
  omega

/-- The g=8 higher adjacent anchor has a stronger residue than just
an odd part: Uold is 1 modulo 8, at every index. -/
theorem eightAnchorModEight {h j i b v y p U W V : Nat}
    (hh : h=20892+32256*j) (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (anchor : b+2=4*V) (route : TwoFarSource b 2 i 0 8 v y) : V%8=1 := by
  have Vr := eightOriginalMiddleShift32 hh hu pFrom pm
  have Hr : h%32=28 := by clear hu pFrom; omega
  obtain ⟨_,Z,_,_,prod,_,_,mass⟩ := twoFarSourceCoordinates route
  change y+3=256*Z at prod
  clear hu hh pFrom route pm
  omega

private theorem powEightModSeven (n : Nat) : 8^n%7=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem powTwoModSevenZero {h : Nat} (hr : h%3=0) :
    2^h%7=1 := by
  have E : h=3*(h/3) := by omega
  conv => lhs; rw [E,Nat.pow_mul]
  exact powEightModSeven _

private theorem eightUSeven {h U : Nat}
    (hr : h%7=4) (P : 2^h%7=1)
    (hu : 258052*U+64513*h+304160=327680*2^h) :
    U%7=6 := by
  have E := congrArg (·%7) hu
  change (258052*U+64513*h+304160)%7=(327680*2^h)%7 at E
  rw [Nat.add_mod (258052*U+64513*h) 304160,
    Nat.add_mod (258052*U) (64513*h),Nat.mul_mod 258052 U,
    Nat.mul_mod 64513 h,Nat.mul_mod 327680 (2^h),hr,P] at E
  change (((4*(U%7))%7+4)%7+3)%7=3 at E
  clear hu
  omega

private theorem eightWSeven {h U W : Nat}
    (P : 2^h%7=1) (ur : U%7=6) (e : 3*U+12289*W=8*2^h+60) :
    W%7=2 := by
  have E := congrArg (·%7) e
  change (3*U+12289*W)%7=(8*2^h+60)%7 at E
  rw [Nat.add_mod (3*U) (12289*W),Nat.add_mod (8*2^h) 60,
    Nat.mul_mod 3 U,Nat.mul_mod 12289 W,Nat.mul_mod 8 (2^h),ur,P] at E
  change (4+(4*(W%7))%7)%7=5 at E
  clear e
  omega

private theorem eightVSeven {h v W : Nat}
    (hr : h%7=4) (P : 2^h%7=1) (wr : W%7=2)
    (e : 12*v+W+3*h+27=8*2^h) : (v+2)%7=1 := by
  have E := congrArg (·%7) e
  change (12*v+W+3*h+27)%7=(8*2^h)%7 at E
  rw [Nat.add_mod (12*v+W+3*h) 27,Nat.add_mod (12*v+W) (3*h),Nat.add_mod (12*v) W,
    Nat.mul_mod 12 v,Nat.mul_mod 3 h,Nat.mul_mod 8 (2^h),hr,P,wr] at E
  change ((((5*(v%7))%7+2)%7+5)%7+6)%7=1 at E
  clear e
  omega

private theorem eightAnchorSeven {h v V : Nat}
    (hr : h%7=4) (P : 2^h%7=1) (vr : (v+2)%7=1)
    (L : 15364*V+3841*(h+24)=(v+2)+10240*2^h+79872) :
    V%7=5 := by
  have E := congrArg (·%7) L
  change (15364*V+3841*(h+24))%7=(v+2+10240*2^h+79872)%7 at E
  rw [Nat.add_mod (15364*V) (3841*(h+24)),Nat.add_mod (v+2+10240*2^h) 79872,
    Nat.add_mod (v+2) (10240*2^h),Nat.mul_mod 15364 V,
    Nat.mul_mod 3841 (h+24),Nat.add_mod h 24,Nat.mul_mod 10240 (2^h),hr,P,vr] at E
  change ((6*(V%7))%7+0)%7=2 at E
  clear L
  omega

theorem eightOldAnchorModSeven {h j v U W V : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (e : 3*U+12289*W=8*2^h+60) (mass : 12*v+W+3*h+27=8*2^h)
    (L : 15364*V+3841*(h+24)=(v+2)+10240*2^h+79872) :
    V%7=5 := by
  have hr : h%7=4 := by clear hu e mass L; omega
  have h3 : h%3=0 := by clear hu e mass L; omega
  have P := powTwoModSevenZero h3
  exact eightAnchorSeven hr P (eightVSeven hr P (eightWSeven P (eightUSeven hr P hu) e) mass) L

/-- At the higher initial depth the only two residue-compatible
even lengths leave a nonzero residue modulo seven. -/
theorem eightMiddleHighBadSeven {h V g X Z : Nat}
    (hh : h%3=0) (vr : V%7=5) (gCases : g=4 ∨ g=10)
    (prod : X=2^g*Z) (eq : 3*V+3*X+Z=8*2^h+3*g+24) :
    False := by
  have P := powTwoModSevenZero hh
  rcases gCases with rfl|rfl
  · change X=16*Z at prod
    omega
  · change X=1024*Z at prod
    omega

#print axioms eightAnchorModEight
#print axioms eightOldAnchorModSeven
#print axioms eightMiddleHighBadSeven
end BB6.F321
