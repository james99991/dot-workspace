import F321G12AdjacentEightLowRefs

set_option maxHeartbeats 450000
namespace BB6.F321

/-- A phase-one reset with this residue can only have an Equal
origin, whose even second counter would have odd valuation. -/
theorem phaseOneNoSixteenModThirtyTwo {a : Nat}
    (ar : a%32=16) : ¬ CounterReach a 1 := by
  intro reach
  obtain ⟨n,nr,src⟩ := equalOnlyAncestor reach (by omega)
  have f : n+2=2*(4^1*(2*(n/16)+1)) := by simp; omega
  exact noAuthenticEvenSecondOddValuation (by omega : n%2=0) f nr

/-- If the odd part is 5 mod 8, the candidate Far parent of a
phase-two reset is impossible. Its only possible predecessor
would be High with even second and odd first counter. -/
theorem noOddFivePhaseTwoFarParent {a d V : Nat}
    (af : a+2=V) (df : d+4=3*V) (vm : V%8=5) :
    ¬ CounterReach a d := by
  intro reach
  cases reach with
  | root => omega
  | @next src cnt a d earlier fromStep =>
    unfold step at fromStep
    split at fromStep
    · simp only [Option.some.injEq,Prod.mk.injEq] at fromStep
      have de : cnt%2=0 := by omega
      have odd : (src+2)%2=1 := by omega
      obtain ⟨k,q,_,P⟩ := authenticEvenSecondValuation earlier de
      rw [P,Nat.pow_succ,show (4^k*4)*(2*q+1)=4*(4^k*(2*q+1)) by ac_rfl,
        show (4*(4^k*(2*q+1)))%2=0 by omega] at odd
      contradiction
    · split at fromStep
      · contradiction
      · split at fromStep
        · simp only [Option.some.injEq,Prod.mk.injEq] at fromStep
          omega
        · split at fromStep
          · simp only [Option.some.injEq,Prod.mk.injEq] at fromStep
            omega
          · split at fromStep <;> simp only [Option.some.injEq,Prod.mk.injEq] at fromStep <;> omega

/-- For the phase-two residue of the second prepared sample, any
authentic occurrence must have a Middle origin, not Far. -/
theorem phaseTwoTwentyModThirtyTwoHasNoFarOrigin {b a d : Nat}
    (b20 : (b+2)%32=20) (first : b=4*a+6) (second : d-3*a=2) :
    ¬ CounterReach a d := by
  exact noOddFivePhaseTwoFarParent (V:=a+2) rfl (by omega) (by omega)

private theorem eightOriginalU512AtFour {h j U : Nat}
    (hh : h=20892+32256*j) (j4 : j%4=0)
    (hu : 258052*U+64513*h+304160=327680*2^h) :
    U%512=145 := by
  have H : h%2048=412 := by clear hu; omega
  have E := congrArg (·%2048) hu
  change (258052*U+64513*h+304160)%2048=(327680*2^h)%2048 at E
  rw [Nat.add_mod (258052*U+64513*h) 304160,Nat.add_mod (258052*U) (64513*h),
    Nat.mul_mod 258052 U,Nat.mul_mod 64513 h,Nat.mul_mod 327680 (2^h),H] at E
  simp only [show (258052:Nat)%2048=4 by decide,
    show (64513:Nat)%2048*412%2048=412 by decide,
    show (304160:Nat)%2048=1056 by decide,
    show (327680:Nat)%2048=0 by decide,Nat.zero_mul,Nat.zero_mod] at E
  clear hu H hh j4
  omega

private theorem eightOriginalShift128AtFour {h j p v U W : Nat}
    (hh : h=20892+32256*j) (j4 : j%4=0)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6) : (v+2)%128=56 := by
  have UR := eightOriginalU512AtFour hh j4 hu
  have H : h%512=412 := by clear hu pFrom; omega
  clear hu hh j4
  omega

theorem eightOldAnchorOneModThirtyTwoAtFour {h j i b v y p U W V : Nat}
    (hh : h=20892+32256*j) (j4 : j%4=0) (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (anchor : b+2=4*V) (route : TwoFarSource b 2 i 0 8 v y) :
    V%32=1 := by
  have VM := eightOriginalShift128AtFour hh j4 hu pFrom pm
  have HR : h%128=28 := by clear hu pFrom route; omega
  obtain ⟨_,Z,_,_,prod,_,_,mass⟩ := twoFarSourceCoordinates route
  change y+3=256*Z at prod
  clear hu hh pFrom route pm
  omega

private theorem phaseOneElevenAtFourNoSource {h r old V X : Nat}
    (H : h%32=28) (rd : r+2=h) (vm : V%32=1) (xm : X%32=0)
    (mass : old+1+r+11+11=V+X) : ¬CounterReach old 1 := by
  exact phaseOneNoSixteenModThirtyTwo (by omega)

private theorem phaseTwoEightAtFourResidue {h r old V X : Nat}
    (H : h%32=28) (rd : r+2=h) (vm : V%32=1) (xm : X%32=0)
    (mass : old+2+r+8+11=V+X) : (old+2)%32=20 := by omega

/-- At every j divisible by four, phase one's shortest lower tail
is excluded; phase two's shortest lower tail has no Far source. -/
theorem nineG12AdjacentEightOneFarAtFour
    {h j i b v y p U W old c r g x s : Nat}
    (hh : h=20892+32256*j) (j4 : j%4=0)
    (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (route : TwoFarSource b 2 i 0 8 v y)
    (hc : c=1 ∨ c=2) (oldReach : CounterReach old c)
    (source : EightEarlierOneFar old c r g x s)
    (endStep : step x s=some (b,2)) :
    (c=1 → g≠11) ∧
    (c=2 → g=8 → ∀ a d, old=4*a+6 → d-3*a=2 → ¬CounterReach a d) := by
  obtain ⟨rd,out,_,_,_⟩ := nineG12AdjacentEightOneFarOriginLow hh dep hu pFrom pm e route
    hc oldReach source endStep
  obtain ⟨V,anchor,_,_,_,_⟩ := nineG12OlderAdjacentEightNoDirectAncestor hh dep hu pFrom pm e route
  have VM := eightAnchorModEight hh dep hu pFrom pm anchor route
  have V32 := eightOldAnchorOneModThirtyTwoAtFour hh j4 dep hu pFrom pm anchor route
  have H32 : h%32=28 := by clear hu e pFrom route; omega
  have xf : x+2=V := by clear hu e pFrom route; omega
  obtain ⟨gp,reach,mass,Z,zp,prod,eq⟩ := eightEarlierOneFarData xf VM source oldReach
  refine ⟨?_,?_⟩
  · intro c1 g11
    subst c
    subst g
    have X32 : (s+3)%32=0 := by
      change s+3=2048*Z at prod
      rw [prod,show (2048:Nat)=32*64 by decide,Nat.mul_assoc,Nat.mul_mod_right]
    exact phaseOneElevenAtFourNoSource H32 rd V32 X32 mass oldReach
  · intro c2 g8 a d outa outd
    subst c
    subst g
    have X32 : (s+3)%32=0 := by
      change s+3=256*Z at prod
      rw [prod,show (256:Nat)=32*8 by decide,Nat.mul_assoc,Nat.mul_mod_right]
    exact phaseTwoTwentyModThirtyTwoHasNoFarOrigin
      (phaseTwoEightAtFourResidue H32 rd V32 X32 mass) outa outd

#print axioms eightOldAnchorOneModThirtyTwoAtFour
#print axioms nineG12AdjacentEightOneFarAtFour
#print axioms phaseOneNoSixteenModThirtyTwo
#print axioms noOddFivePhaseTwoFarParent
#print axioms phaseTwoTwentyModThirtyTwoHasNoFarOrigin
end BB6.F321
