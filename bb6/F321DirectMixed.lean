import F321DirectReset

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem fixedPowMod7 {h : Nat} (hm : h%3=0) :
    2^h%7=1 := by
  have E : h=3*(h/3) := by omega
  have H : 2^h=8^(h/3) := by
    calc
      2^h=2^(3*(h/3)) := congrArg (fun n : Nat => (2:Nat)^n) E
      _ = _ := by rw [Nat.pow_mul]
  rw [H]
  generalize h/3 = n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]


private theorem nineUres7 {h U j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h) :
    U%7=6 := by
  have P := fixedPowMod7 (h:=h) (by omega)
  have hm : h%7=4 := by omega
  have C := congrArg (·%7) hu
  change (258052*U+64513*h+304160)%7=(327680*2^h)%7 at C
  rw [Nat.add_mod (258052*U+64513*h) 304160 7,Nat.add_mod (258052*U) (64513*h) 7,
    Nat.mul_mod 258052 U 7,Nat.mul_mod 64513 h 7,Nat.mul_mod 327680 (2^h) 7,hm,P] at C
  simp only [show 258052%7=4 by decide,show 64513%7=1 by decide,
    show 327680%7=3 by decide,Nat.mul_one,Nat.one_mul] at C
  clear hh hu hm P
  omega

private theorem closeNineCenter {U Y P : Nat} (Ures : U%7=6)
    (Pres : P%7=1) (eq : 3*U+7*Y=16*P+27) : False := by omega

/-- For the larger family, allowing exactly one earlier Far
still pins the length of the initial High block to h-1.
This is a necessary statement; the final High block and the
authentic predecessor of the older reset are not decided. -/
theorem nineOneFarForcesDepth {c i g U X Y h j : Nat}
    (hh : h=20892+32256*j)
    (hU : 258052*U+64513*h+304160=327680*2^h)
    (hc : c=1 ∨ c=2) (gpos : 1≤g)
    (hPhase : if c=1 then (i+g)%2=1 else (i+g)%2=0)
    (ymin : 4≤Y) (prod : X=2^g*Y) (band : DirectBand 0 U X)
    (eq : 3*U+3*X+Y=4*((c+3)*2^i)+3*g+24) :
    i+1=h := by
  have pow := powerDominates (h:=h) (by omega)
  simp only [DirectBand,Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero] at band
  obtain ⟨Ulo,U99,Uhi⟩ := nineUBounds hU pow
  have Ures7 := nineUres7 hh hU
  clear hU
  have Xhi : X<4*2^h := by omega
  have gBound : g<h := by
    by_cases hv : h≤g
    · have P := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) hv
      have Q := Nat.mul_le_mul_right Y P
      have T := Nat.mul_le_mul_left (2^h) ymin
      simp only [Nat.mul_comm (2^h) 4] at T
      omega
    · omega
  have Yhi : 2*Y≤X := by
    have H := Nat.mul_le_mul_right Y
      (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) gpos)
    simpa only [Nat.pow_one,←prod] using H
  have Big : 3*U+3*X+Y<18*2^h := by omega
  have iHi : i≤h := by
    by_cases t : h+1≤i
    · have H := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) t
      rw [Nat.pow_succ] at H
      rcases hc with rfl|rfl <;> simp only [show (1:Nat)+3=4 by decide,show (2:Nat)+3=5 by decide] at eq <;> omega
    · omega
  have iLo : h≤i+1 := by
    by_cases t : i+2≤h
    · have H := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) t
      rw [Nat.pow_add] at H
      change 2^i*4≤2^h at H
      rcases hc with rfl|rfl <;> simp only [show (1:Nat)+3=4 by decide,show (2:Nat)+3=5 by decide] at eq <;> omega
    · omega
  by_cases E : i=h
  · rw [E] at eq hPhase
    have C : c=1 := by
      rcases hc with h1|h2
      · exact h1
      · subst c
        change 3*U+3*X+Y=4*(5*2^h)+3*g+24 at eq
        omega
    subst c
    simp only [ite_true] at hPhase
    have G : g%2=1 := by omega
    have gz : g=1 := by
      by_cases t : 3≤g
      · have K := Nat.mul_le_mul_right Y
          (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) t)
        change 8*Y≤2^g*Y at K
        rw [←prod] at K
        have E' := U99
        change 3*U+3*X+Y=4*(4*2^h)+3*g+24 at eq
        omega
      · omega
    rw [gz] at prod eq
    change X=2*Y at prod
    change 3*U+3*X+Y=4*(4*2^h)+3+24 at eq
    have P := fixedPowMod7 (h:=h) (by omega)
    exact False.elim (closeNineCenter (Y:=Y) Ures7 P (by omega))
  · omega



private theorem nineUres24 {U h j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h) :
    U%24=9 := by
  have P := powerTwoModThree h
  simp only [show h%2=0 by clear hu; omega,ite_true] at P
  have hm : h%96=60 := by clear hu P; omega
  have hn : (258052*U)%96=(4*U)%96 := by
    rw [Nat.mul_mod 258052 U 96,Nat.mul_mod 4 U 96]
  have hr : (327680*2^h)%96=32 := by
    clear hu hh hm hn
    rw [Nat.mul_mod 327680 (2^h) 96,show 327680%96=32 by decide]
    omega
  have he : (64513*h)%96=60 := by rw [Nat.mul_mod,hm]
  have q := congrArg (·%96) hu
  change (258052*U+64513*h+304160)%96=(327680*2^h)%96 at q
  rw [Nat.add_mod (258052*U+64513*h) 304160 96,Nat.add_mod (258052*U) (64513*h) 96,
    he,hn,hr,show 304160%96=32 by decide] at q
  clear hh hu P hm hn hr he
  omega

/-- If the shorter final High block is two moves after the
earlier Far, the phase-one older reset would have p=4 mod24. -/
theorem nineOneFarTwoNoReset {p U X Y h j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (prod : X=4*Y) (eq : 3*U+13*Y=8*2^h+30)
    (mass : p+h+13=U+X) :
    ¬ CounterReach p 1 := by
  intro r
  have P := powerTwoModThree h
  simp only [show h%2=0 by clear hu; omega,ite_true] at P
  have Ures := nineUres24 hh hu
  clear hu
  have Yres : Y%6=5 := by omega
  have Q := phaseOneAuthenticResidues r
  omega

/-- On the phase-two one-Far route, an odd final High length
congruent to 3 mod16 gives exact odd valuation at the older reset. -/
theorem nineOneFarPhaseTwoModSixteen {p U X Y h j g : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (prod : X=2^g*Y) (eq : 3*U+3*X+Y=10*2^h+3*g+24)
    (mass : p+h+g+12=U+X) (gg : g%16=3) :
    ¬ CounterReach p 2 := by
  have P := scaleDvd (h:=h) (m:=8) (by omega)
  obtain ⟨t,pt⟩ := P
  change 2^h=256*t at pt
  have Um := nineUres hh hu
  clear hu
  have P' := scaleDvd (h:=g) (m:=3) (by omega)
  obtain ⟨z,pz⟩ := P'
  change 2^g=8*z at pz
  rw [pz,Nat.mul_assoc] at prod
  have ye : Y%2=0 := by omega
  have Xe : X%16=0 := by
    have H : Y=2*(Y/2) := by omega
    have Q : X=16*(z*(Y/2)) := by
      calc
        X = 8*z*Y := by simpa only [Nat.mul_assoc] using prod
        _ = 8*z*(2*(Y/2)) := congrArg (fun y : Nat => 8*z*y) H
        _ = (8*2)*(z*(Y/2)) := by ac_rfl
        _ = _ := rfl
    omega
  have V : p+2=2*(4^1*(2*((p+2)/16)+1)) := by simp; omega
  exact noAuthenticEvenSecondOddValuation (by decide) V


theorem oneFarPhaseParity {c i g U X Y : Nat}
    (hc : c=1 ∨ c=2) (xo : X%3=2) (prod : X=2^g*Y)
    (eq : 3*U+3*X+Y=4*((c+3)*2^i)+3*g+24) :
    if c=1 then (i+g)%2=1 else (i+g)%2=0 := by
  have E : Y%3=((c+3)*2^i)%3 := by omega
  rw [prod,Nat.mul_mod (2^g) Y 3,powerTwoModThree g,E,Nat.mul_mod (c+3) (2^i) 3,powerTwoModThree i] at xo
  rcases hc with rfl|rfl <;> by_cases gi : g%2=0 <;> by_cases ii : i%2=0 <;>
    simp [gi,ii] at xo ⊢ <;> omega

/-- A further divisibility cut on the live one-Far route, when
the final High length is 1 mod3. -/
theorem nineOneFarModSeven {c i g U X Y h j : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (hc : c=1 ∨ c=2) (ig : i+1=h) (gm : g%3=1)
    (prod : X=2^g*Y) (eq : 3*U+3*X+Y=4*((c+3)*2^i)+3*g+24) :
    if c=1 then g%7=0 else g%7=4 := by
  have Ures := nineUres7 hh hu
  clear hu
  have P := fixedPowMod7 (h:=h) (by omega)
  have ih : 2^h=2^i*2 := by rw [←ig,Nat.pow_succ]
  have ir : 2^i%7=4 := by omega
  have J : g=(g-1)+1 := by omega
  have G := fixedPowMod7 (h:=g-1) (by omega)
  have E : 2^g=2^(g-1)*2 := by
    calc
      2^g = 2^((g-1)+1) := congrArg (fun n : Nat => (2:Nat)^n) J
      _ = _ := by rw [Nat.pow_succ]
  have Gm : 2^g%7=2 := by omega
  have F : 2^g=7*(2^g/7)+2 := by omega
  rw [F,Nat.add_mul,Nat.mul_assoc] at prod
  clear E F G P ih hh ig gm Gm
  rcases hc with rfl|rfl
  · simp only [ite_true,show (1:Nat)+3=4 by decide] at eq ⊢
    omega
  · simp only [show (2:Nat)≠1 by decide,ite_false,show (2:Nat)+3=5 by decide] at eq ⊢
    omega


private theorem xEvenMultiple {g Y X : Nat} (hg : 1≤g)
    (hy : Y%2=0) (prod : X=2^g*Y) : X%4=0 := by
  obtain ⟨z,hz⟩ := scaleDvd (h:=g) (m:=1) hg
  change 2^g=2*z at hz
  have E : Y=2*(Y/2) := by omega
  have K : X=4*(z*(Y/2)) := by
    calc
      X = (2*z)*(2*(Y/2)) := by rw [prod,hz,←E]
      _ = (2*2)*(z*(Y/2)) := by ac_rfl
      _ = _ := rfl
  omega

private theorem xMultipleEight {g Y X : Nat} (hg : 3≤g) (prod : X=2^g*Y) :
    X%8=0 := by
  obtain ⟨z,hz⟩ := scaleDvd (h:=g) (m:=3) hg
  change 2^g=8*z at hz
  rw [prod,hz,Nat.mul_assoc,Nat.mul_mod_right]

/-- A genuine one-Far ancestry of the longer family, if it
exists, must go through a substantially longer last High block. -/
theorem nineOneFarLiveDepths {p c i g U X Y h j : Nat}
    (hr : CounterReach p c) (oldEven : p%2=0)
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (hc : c=1 ∨ c=2) (gp : 1≤g)
    (xo : X%3=2) (ym : 4≤Y) (prod : X=2^g*Y)
    (bd : DirectBand 0 U X)
    (eq : 3*U+3*X+Y=4*((c+3)*2^i)+3*g+24)
    (mass : p+c+i+g+11=U+X) :
    i+1=h ∧ ((c=1 ∧ 12≤g) ∨ (c=2 ∧ 11≤g ∧ g%4=3 ∧ g%16≠3)) := by
  have par := oneFarPhaseParity hc xo prod eq
  have D := nineOneFarForcesDepth hh hu hc gp par ym prod bd eq
  have P2 : 2^h=2^i*2 := by rw [←D,Nat.pow_succ]
  have H := nineUres hh hu
  have h4 : h%8=4 := by clear hu eq bd prod mass; omega
  refine ⟨D,?_⟩
  rcases hc with rfl|rfl
  · have ge : g%2=0 := by
      simp only [ite_true] at par
      clear hu eq bd hr mass prod
      omega
    refine Or.inl ⟨rfl,?_⟩
    by_cases small : g=2
    · have X4 : X=4*Y := by rw [prod,small]
      have Q : 3*U+13*Y=8*2^h+30 := by
        rw [small,show (1:Nat)+3=4 by decide] at eq
        clear hu bd
        omega
      exact False.elim (nineOneFarTwoNoReset hh hu X4 Q (by clear hu bd eq prod; omega) hr)
    · have X8 := xMultipleEight (show 3≤g by clear hu eq bd prod mass; omega) prod
      have A : (p+g)%8=2 := by
        clear hu eq bd prod
        omega
      have ph := phaseOneAuthenticResidues hr
      have q : g=4 ∨ g=10 ∨ 12≤g := by
        clear hu eq bd prod mass
        omega
      rcases q with rfl|rfl|ok
      · have Z := nineOneFarModSeven hh hu (Or.inl rfl : (1:Nat)=1 ∨ 1=2) D (by decide : 4%3=1) prod eq
        simp at Z
      · have Z := nineOneFarModSeven hh hu (Or.inl rfl : (1:Nat)=1 ∨ 1=2) D (by decide : 10%3=1) prod eq
        simp at Z
      · exact ok
  · have ge : g%2=1 := by
      simp only [show (2:Nat)≠1 by decide,ite_false] at par
      clear hu eq bd hr mass prod
      omega
    have Q : 3*U+3*X+Y=10*2^h+3*g+24 := by
      change 3*U+3*X+Y=4*(5*2^i)+3*g+24 at eq
      clear hu bd prod mass
      omega
    have Xeven : X%2=0 := by
      obtain ⟨z,hz⟩ := scaleDvd (h:=g) (m:=1) gp
      change 2^g=2*z at hz
      rw [prod,hz,Nat.mul_assoc,Nat.mul_mod_right]
    have ye : Y%2=0 := by
      clear hu eq bd prod mass
      omega
    have X4 := xEvenMultiple gp ye prod
    obtain ⟨k,q,_,T⟩ := authenticEvenSecondValuation hr (by decide)
    have V : (p+2)%4=0 := by
      rw [T]
      have E : 4^(k+1)*(2*q+1)=4*(4^k*(2*q+1)) := by rw [Nat.pow_succ]; ac_rfl
      rw [E,Nat.mul_mod_right]
    have G4 : g%4=3 := by
      clear hu bd eq prod
      omega
    have G16 : g%16≠3 := by
      intro G
      exact nineOneFarPhaseTwoModSixteen hh hu prod Q (by clear hu eq bd prod; omega) G hr
    refine Or.inr ⟨rfl,?_,G4,G16⟩
    have oo : g=7 ∨ 11≤g := by
      clear hu bd eq prod mass
      omega
    rcases oo with rfl|hgt
    · have Z := nineOneFarModSeven hh hu (Or.inr rfl : (2:Nat)=1 ∨ 2=2) D (by decide : 7%3=1) prod eq
      simp at Z
    · exact hgt


/-- For the live phase-two one-Far route, the older reset's
valuation reads the low six bits of 43-g once g≥6. -/
theorem nineOneFarPhaseTwoSixBitCut {p U X Y h j g : Nat}
    (hr : CounterReach p 2)
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (prod : X=2^g*Y) (eq : 3*U+3*X+Y=10*2^h+3*g+24)
    (mass : p+h+g+12=U+X) (gmin : 7≤g) :
    g%8=7 ∨ g%32=27 ∨ g%64=43 := by
  have H := nineUres hh hu
  have hm : h%64=28 := by clear hu prod eq mass; omega
  have Xres : X%64=0 := by
    obtain ⟨z,hz⟩ := scaleDvd (h:=g) (m:=6) (by omega)
    change 2^g=64*z at hz
    rw [prod,hz,Nat.mul_assoc,Nat.mul_mod_right]
  obtain ⟨k,q,_,T⟩ := authenticEvenSecondValuation hr (by decide)
  have V : (p+2)%4=0 := by
    rw [T]
    have E : 4^(k+1)*(2*q+1)=4*(4^k*(2*q+1)) := by rw [Nat.pow_succ]; ac_rfl
    rw [E,Nat.mul_mod_right]
  have g4 : g%4=3 := by clear hu eq prod; omega
  by_cases z : g%16=3
  · exact False.elim (nineOneFarPhaseTwoModSixteen hh hu prod eq mass z hr)
  have n11 : g%64≠11 := by
    intro e
    have q : (p+2)%64=32 := by clear hu eq prod T; omega
    have D : p+2=2*(4^2*(2*((p+2)/64)+1)) := by
      clear hu eq prod T
      simp
      omega
    exact noAuthenticEvenSecondOddValuation (by decide) D hr
  clear hu eq prod T
  omega

#print axioms nineOneFarPhaseTwoSixBitCut

#print axioms nineOneFarLiveDepths

#print axioms nineOneFarModSeven

#print axioms oneFarPhaseParity

#print axioms nineOneFarTwoNoReset
#print axioms nineOneFarPhaseTwoModSixteen

#print axioms nineOneFarForcesDepth



end BB6.F321
