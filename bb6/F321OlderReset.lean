import F321DirectReset
import F321MovingHighGate

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace BB6.F321

/-- Two genuine phase-one residue exclusions. Equal is forced,
then a Far and a short High block are forced backward. -/
theorem phaseOne88NoReach {p : Nat} (hm : p%128=88) : ¬ CounterReach p 1 := by
  intro r
  let t := p/128
  have P : p=128*t+88 := by dsimp [t]; omega
  obtain ⟨n,hr,hn⟩ := equalOnlyAncestor r (by omega)
  let U := 16*t+11
  let C := 8*U-5
  let Y := 14*t+9
  have H : n+2=4*U := by dsimp [U]; omega
  have G : C+6=n+n+5 := by dsimp [C,U]; omega
  have F : U+8*Y=C := by dsimp [C,Y,U]; omega
  have notH := movingHighThreeBad (C:=C) (Y:=Y)
    (by dsimp [C,Y,U]; omega) (by dsimp [Y]; omega)
    (by dsimp [Y]; omega) (by dsimp [C,U]; omega)
  exact excludeEvenByMovingHigh (a:=n) (d:=n) (k:=1) (U:=U) (C:=C) (E:=8*Y)
    (by omega) (by omega) (by simpa using H) G F notH hr

theorem phaseOne24Mod512NoReach {p : Nat} (hm : p%512=24) : ¬ CounterReach p 1 := by
  intro r
  let t := p/512
  have P : p=512*t+24 := by dsimp [t]; omega
  obtain ⟨n,hr,hn⟩ := equalOnlyAncestor r (by omega)
  let U := 64*t+3
  let C := 8*U-5
  let Y := 28*t+1
  have H : n+2=4*U := by dsimp [U]; omega
  have G : C+6=n+n+5 := by dsimp [C,U]; omega
  have F : U+16*Y=C := by dsimp [C,Y,U]; omega
  by_cases z : t=0
  · have E : n=10 := by omega
    subst n
    obtain ⟨x,y,hxy,h1,h2⟩ := peelFarTower (U:=3) 1 hr (by decide) (by decide) (by decide)
    have X : x=1 := by omega
    have Y0 : y=13 := by omega
    rw [X,Y0] at hxy
    have h := aboveResetOnlyHigh hxy (by decide) (by decide)
    change CounterReach 8 5 at h
    have e := aboveResetOnlyHigh h (by decide) (by decide)
    change CounterReach 11 1 at e
    have z := phaseOneAuthenticResidues e
    omega
  · have notH := movingHighFourBad (C:=C) (Y:=Y) (k:=0) (q:=121*t+3)
      (by dsimp [C,Y,U]; omega) (by dsimp [Y]; omega)
      (by dsimp [Y]; omega) (by dsimp [C,U]; omega)
      (by dsimp [C,Y,U]; simp; omega)
    exact excludeEvenByMovingHigh (a:=n) (d:=n) (k:=1) (U:=U) (C:=C) (E:=16*Y)
      (by omega) (by omega) (by simpa using H) G F notH hr


/-- For the remaining phase-one g=12 one-Far route, put v equal
to the first counter immediately before its older Middle reset.
The quotient equation gives a clean linear relation for v. -/
theorem nineG12MiddleMass {p v U Y h : Nat}
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6)
    (eq : 3*U+12289*Y=8*2^h+60) :
    12*v+Y+3*h+27=8*2^h := by omega

theorem nineG12PhaseOneMod24 {p U Y h j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (eq : 3*U+12289*Y=8*2^h+60) :
    p%24=6 := by
  have P := powerTwoModThree h
  simp only [show h%2=0 by clear hu eq pFrom; omega,ite_true] at P
  have hm : h%96=60 := by clear hu eq pFrom; omega
  have hn : (258052*U)%96=(4*U)%96 := by
    rw [Nat.mul_mod 258052 U 96,Nat.mul_mod 4 U 96]
  have hr : (327680*2^h)%96=32 := by
    clear hu hh hm hn eq pFrom
    rw [Nat.mul_mod 327680 (2^h) 96,show 327680%96=32 by decide]
    omega
  have he : (64513*h)%96=60 := by rw [Nat.mul_mod,hm]
  have B := congrArg (·%96) hu
  change (258052*U+64513*h+304160)%96=(327680*2^h)%96 at B
  rw [Nat.add_mod (258052*U+64513*h) 304160 96,Nat.add_mod (258052*U) (64513*h) 96,
    he,hn,hr,show 304160%96=32 by decide] at B
  clear hu hr he hn
  -- With g=12, multiply modulo six before converting Y to X.
  have PowE : 2^h%2=0 := by
    obtain ⟨t,pt⟩ := scaleDvd (h:=h) (m:=1) (by omega)
    change 2^h=2*t at pt
    omega
  omega

/-- An Equal source cannot write this phase-one residue. This
distinguishes a genuine older reset from a bare prepared anchor. -/
theorem phaseOneSixNoEqualSource {p n : Nat} (hm : p%24=6) (big : 6<p) (h : p=2*n+4) :
    ¬ CounterReach n n := by
  intro r
  have z := authenticCounterPolarity r
  unfold CounterPolarity at z
  rcases z with seed|one|two <;> omega

private theorem highBeforeOlderMiddleIndex {h n c Z : Nat}
    (hc : c=1 ∨ c=2) (g : Z=(c+3)*2^n)
    (lo : 5*2^h<8*Z) (hi : Z<2*2^h) : n+2=h := by
  have tooSmall : ¬ n+3≤h := by
    intro w
    have H := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) w
    rw [Nat.pow_add] at H
    change 2^n*8≤2^h at H
    rcases hc with rfl|rfl <;> simp only [show (1:Nat)+3=4 by decide,show (2:Nat)+3=5 by decide] at g <;> omega
  have tooLarge : ¬ h≤n+1 := by
    intro w
    have H := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) w
    rw [Nat.pow_succ] at H
    rcases hc with rfl|rfl <;> simp only [show (1:Nat)+3=4 by decide,show (2:Nat)+3=5 by decide] at g <;> omega
  omega

private theorem olderMiddleBounds {h v Y y : Nat} (hmin : 32≤h)
    (M : 12*v+Y+3*h+27=8*2^h) (Yb : 12289*Y≤8*2^h+60)
    (mid : v<y ∧ y≤3*v) :
    5*2^h<8*(y+3) ∧ y+3<2*2^h := by
  have P := powerDominates hmin
  generalize 2^h=P0 at *
  have E : 1000*Y<P0 := by omega
  exact ⟨by omega,by omega⟩

/-- If the older Middle itself follows only Highs from the
preceding reset, its phase and High depth are uniquely forced. -/
theorem nineG12EarlierHighs {h j p b c n v y U Y : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (eq : 3*U+12289*Y=8*2^h+60)
    (hc : c=1 ∨ c=2)
    (older : CounterReach v y)
    (highs : ∀ i<n, highBlockGood b c i)
    (runH : run n (b,c)=some (v,y)) :
    c=1 ∧ n+2=h ∧ b+h+2=v+2^h := by
  have R := nineG12PhaseOneMod24 hh hu pFrom eq
  have V : v%6=0 := by clear hu eq pFrom; omega
  have Pol := authenticCounterPolarity older
  unfold CounterPolarity at Pol
  have yPhase : (y+3)%3=1 := by clear hu eq pFrom; omega
  have M := nineG12MiddleMass pFrom mid.1 eq
  obtain ⟨lo,hi⟩ := olderMiddleBounds (h:=h) (v:=v) (Y:=Y) (y:=y)
    (by clear hu eq pFrom; omega) M (by clear hu pFrom; omega) ⟨mid.2.1,mid.2.2.1⟩
  have Q := highGuardBlock n b c highs
  dsimp only at Q
  rw [runH] at Q
  simp only [Option.some.injEq,Prod.mk.injEq] at Q
  have Z : y+3=(c+3)*2^n := by
    have E := Nat.mul_le_mul_left (c+3) (show 1≤2^n from Nat.pow_pos (by decide))
    simp only [Nat.mul_one] at E
    clear hu eq pFrom
    omega
  have E := highBeforeOlderMiddleIndex hc Z lo hi
  have he : n%2=0 := by clear hu eq pFrom older M; omega
  have T := powerTwoModThree n
  simp [he] at T
  have c1 : c=1 := by
    rcases hc with H|H
    · exact H
    · rw [H] at Z
      change y+3=5*2^n at Z
      clear hu eq pFrom older M
      omega
  refine ⟨c1,E,?_⟩
  have P : 2^h=2^n*4 := by rw [←E,Nat.pow_add] <;> rfl
  rw [c1] at Z Q
  change y+3=4*2^n at Z
  clear hu eq pFrom M
  omega


private theorem nineUres512 {h U j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (hj : j%4=2) : U%512=401 := by
  have hm : h%2048=1436 := by clear hu; omega
  have L : (258052*U)%2048=(4*U)%2048 := by
    rw [Nat.mul_mod 258052 U 2048,Nat.mul_mod 4 U 2048]
  have H : (64513*h)%2048=1436 := by rw [Nat.mul_mod,hm]
  have R : (327680*2^h)%2048=0 := by
    rw [Nat.mul_mod,show 327680%2048=0 by decide,Nat.zero_mul]
  have Q := congrArg (·%2048) hu
  change (258052*U+64513*h+304160)%2048=(327680*2^h)%2048 at Q
  rw [Nat.add_mod (258052*U+64513*h) 304160 2048,Nat.add_mod (258052*U) (64513*h) 2048,
    L,H,R,show 304160%2048=1056 by decide] at Q
  clear hu hh hm L H R
  omega

private theorem nineUres512Odd {h U j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (hj : j%4=1) : U%512=273 := by
  have hm : h%2048=1948 := by clear hu; omega
  have L : (258052*U)%2048=(4*U)%2048 := by
    rw [Nat.mul_mod 258052 U 2048,Nat.mul_mod 4 U 2048]
  have H : (64513*h)%2048=1948 := by rw [Nat.mul_mod,hm]
  have R : (327680*2^h)%2048=0 := by
    rw [Nat.mul_mod,show 327680%2048=0 by decide,Nat.zero_mul]
  have Q := congrArg (·%2048) hu
  change (258052*U+64513*h+304160)%2048=(327680*2^h)%2048 at Q
  rw [Nat.add_mod (258052*U+64513*h) 304160 2048,Nat.add_mod (258052*U) (64513*h) 2048,
    L,H,R,show 304160%2048=1056 by decide] at Q
  clear hu hh hm L H R
  omega

private theorem nineUres2048 {h U j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (hj : j%16=12) : U%2048=145 := by
  have Ures := nineUres hh hu
  have hm : h%8192=6556 := by clear hu; omega
  have L : (258052*U)%8192=(4*U+4096)%8192 := by
    rw [Nat.mul_mod 258052 U 8192,show 258052%8192=4100 by decide]
    clear hu hh hm
    omega
  have H : (64513*h)%8192=2460 := by rw [Nat.mul_mod,hm]
  have R : (327680*2^h)%8192=0 := by
    rw [Nat.mul_mod,show 327680%8192=0 by decide,Nat.zero_mul]
  have Q := congrArg (·%8192) hu
  change (258052*U+64513*h+304160)%8192=(327680*2^h)%8192 at Q
  rw [Nat.add_mod (258052*U+64513*h) 304160 8192,Nat.add_mod (258052*U) (64513*h) 8192,
    L,H,R,show 304160%8192=1056 by decide] at Q
  clear hu hh hm L H R Ures
  omega

/-- The competing fork in the older backward graph also closes:
the H parent has shifted A=2 mod4, while the F parent has
an odd first counter and an even second counter. -/
theorem phaseOne56NoReach {p : Nat} (hm : p%128=56) : ¬ CounterReach p 1 := by
  intro r
  let t := p/128
  have P : p=128*t+56 := by dsimp [t]; omega
  obtain ⟨n,hr,hn⟩ := equalOnlyAncestor r (by omega)
  have f : n+2=4^1*(16*t+7) := by simp; omega
  obtain ⟨a,d,rt,ha,hd⟩ := peelFarTower 1 hr (by omega) (by omega) f
  have E : a=16*t+5 := by omega
  have D : d=112*t+41 := by omega
  rw [E,D] at rt
  have H := aboveResetOnlyHigh rt (by omega) (by omega)
  have p1 : CounterReach (72*t+26) (56*t+19) := by
    have X : (112*t+41-3)/2=56*t+19 := by omega
    rw [X] at H
    have Y : 16*t+5+(56*t+19)+2=72*t+26 := by omega
    rwa [Y] at H
  rcases inverseAboveReset p1 (by omega) with ⟨_,hH⟩|⟨_,_,hF⟩
  · have K : (56*t+19-3)/2=28*t+8 := by omega
    rw [K] at hH
    have Y : 72*t+26+(28*t+8)+2=100*t+36 := by omega
    rw [Y] at hH
    have bad := counterEvenDRequiresFour hH (by omega) (by omega)
    omega
  · have K : (72*t+26-6)/4=18*t+5 := by omega
    rw [K] at hF
    have bad := counterEvenDRequiresFour hF (by omega) (by omega)
    omega

#print axioms phaseOne56NoReach


theorem nineG12PreviousHighNoReset {h j p b c n v y U Y : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*Y)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (eq : 3*U+12289*Y=8*2^h+60)
    (hc : c=1 ∨ c=2)
    (older : CounterReach v y)
    (highs : ∀ i<n, highBlockGood b c i)
    (runH : run n (b,c)=some (v,y))
    (bad : j%4=1 ∨ j%4=2 ∨ j%16=12) : ¬ CounterReach b c := by
  obtain ⟨rfl,_,edge⟩ := nineG12EarlierHighs hh hu pFrom mid eq hc older highs runH
  obtain ⟨t,P⟩ := scaleDvd (h:=h) (m:=9) (by clear hu pFrom eq; omega)
  change 2^h=512*t at P
  rcases bad with bad|bad|bad
  · have H := nineUres512Odd hh hu bad
    have B : b%128=56 := by
      clear hu eq older highs runH
      omega
    exact phaseOne56NoReach B
  · have H := nineUres512 hh hu bad
    have B : b%128=88 := by
      clear hu eq older highs runH
      omega
    exact phaseOne88NoReach B
  · have H := nineUres2048 hh hu bad
    have B : b%512=24 := by
      clear hu eq older highs runH
      omega
    exact phaseOne24Mod512NoReach B

#print axioms nineG12PreviousHighNoReset

#print axioms nineG12MiddleMass
#print axioms nineG12PhaseOneMod24
#print axioms phaseOneSixNoEqualSource
#print axioms nineG12EarlierHighs


#print axioms phaseOne88NoReach
#print axioms phaseOne24Mod512NoReach
end BB6.F321
