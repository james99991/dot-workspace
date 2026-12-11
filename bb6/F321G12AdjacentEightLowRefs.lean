import F321G12AdjacentEightLowBranches

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem eightOriginalU256 {h U J : Nat}
    (hr : h%1024=J)
    (hu : 258052*U+64513*h+304160=327680*2^h) :
    (4*(U%1024)+J+32)%1024=0 := by
  have E := congrArg (·%1024) hu
  change (258052*U+64513*h+304160)%1024=(327680*2^h)%1024 at E
  rw [Nat.add_mod (258052*U+64513*h) 304160,Nat.add_mod (258052*U) (64513*h),
    Nat.mul_mod 258052 U,Nat.mul_mod 64513 h,Nat.mul_mod 327680 (2^h),hr] at E
  simp only [show (258052:Nat)%1024=4 by decide,show (64513:Nat)%1024=1 by decide,
    show (304160:Nat)%1024=32 by decide,show (327680:Nat)%1024=0 by decide,Nat.zero_mul,Nat.one_mul] at E
  clear hu hr
  omega

private theorem eightOriginalMiddleShift64 {h j p v U W : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6) :
    (v+2)%64=if j%2=0 then 56 else 24 := by
  have J : h%256=156 := by clear hu pFrom; omega
  by_cases even : j%2=0
  · have H : h%1024=412 := by clear hu pFrom; omega
    have R := eightOriginalU256 H hu
    simp only [if_pos even]
    clear hu hh H
    omega
  · have H : h%1024=924 := by clear hu pFrom; omega
    have R := eightOriginalU256 H hu
    simp only [if_neg even]
    clear hu hh H
    omega

theorem eightOldAnchorModSixteen {h j i b v y p U W V : Nat}
    (hh : h=20892+32256*j) (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (anchor : b+2=4*V) (route : TwoFarSource b 2 i 0 8 v y) :
    V%16=if j%2=0 then 1 else 9 := by
  have Vr := eightOriginalMiddleShift64 hh hu pFrom pm
  have Hr : h%64=28 := by clear hu pFrom; omega
  obtain ⟨_,Z,_,_,prod,_,_,mass⟩ := twoFarSourceCoordinates route
  change y+3=256*Z at prod
  clear hu hh pFrom route pm
  by_cases even : j%2=0 <;> simp [even] at Vr ⊢ <;> omega

private theorem eightOldAnchorThreeCore {h v V : Nat}
    (h3 : h%3=0) (h2 : h%2=0) (v3 : v%3=0)
    (eq : 15364*V+3841*(h+24)=(v+2)+10240*2^h+79872) :
    V%3=0 := by
  have P := powerTwoModThree h
  rw [if_pos h2] at P
  have E := congrArg (·%3) eq
  change (15364*V+3841*(h+24))%3=(v+2+10240*2^h+79872)%3 at E
  rw [Nat.add_mod (15364*V) (3841*(h+24)),Nat.add_mod (v+2+10240*2^h) 79872,
    Nat.add_mod (v+2) (10240*2^h),Nat.add_mod v 2,Nat.mul_mod 15364 V,
    Nat.mul_mod 3841 (h+24),Nat.add_mod h 24,Nat.mul_mod 10240 (2^h),h3,v3,P] at E
  simp at E
  exact E

theorem eightOldAnchorModThree {h j i b v y p U W V : Nat}
    (hh : h=20892+32256*j) (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (anchor : b+2=4*V) (route : TwoFarSource b 2 i 0 8 v y) :
    V%3=0 := by
  have R := nineG12PhaseOneMod24 hh hu pFrom e
  have v3 : v%3=0 := by clear hu e pFrom route; omega
  have h3 : h%3=0 := by clear hu e pFrom route; omega
  have h2 : h%2=0 := by clear hu e pFrom route; omega
  exact eightOldAnchorThreeCore h3 h2 v3 (eightAnchorLinear dep anchor route)

private theorem eightPhaseOneLowerModTwentyFour {h r old g V X Z : Nat}
    (dep : r+2=h) (h8 : h%8=4) (h3 : h%3=0) (vm : V%8=1) (v3 : V%3=0)
    (gmin : 11≤g) (lat : g%8=3)
    (mass : old+1+r+g+11=V+X) (prod : X=2^g*Z) (x3 : X%3=2)
    (oldR : CounterReach old 1) :
    g%24=11 := by
  obtain ⟨q,hq⟩ := scaleDvd (h:=g) (m:=3) (by omega)
  change 2^g=8*q at hq
  have X8 : X%8=0 := by rw [prod,hq,Nat.mul_assoc,Nat.mul_mod_right]
  have R := phaseOneAuthenticResidues oldR
  omega

private theorem eightNoOddPhaseTwoModSixteen {old : Nat} (oldR : CounterReach old 2) :
    (old+2)%16≠8 := by
  intro eight
  have A : old+2=2*(4^1*(2*(old/16)+1)) := by simp; omega
  exact noAuthenticEvenSecondOddValuation (by decide) A oldR

private theorem eightPhaseTwoLowerModSixteen {h r j old g V X Z : Nat}
    (dep : r+2=h) (h16 : h%16=12) (vm : V%16=if j%2=0 then 1 else 9)
    (gmin : 4≤g) (mass : old+2+r+g+11=V+X) (prod : X=2^g*Z)
    (oldR : CounterReach old 2) :
    g%16≠if j%2=0 then 4 else 12 := by
  obtain ⟨q,hq⟩ := scaleDvd (h:=g) (m:=4) gmin
  change 2^g=16*q at hq
  have X16 : X%16=0 := by rw [prod,hq,Nat.mul_assoc,Nat.mul_mod_right]
  have R := eightNoOddPhaseTwoModSixteen oldR
  by_cases even : j%2=0 <;> simp [even] at vm ⊢ <;> omega

private theorem eightPhaseTwoMinEight {g : Nat}
    (m : 4≤g) (q : g%4=0) (seven : g%3=1 → g%7=0) : 8≤g := by
  by_cases small : g<8
  · have eq : g=4 := by omega
    subst g
    exact False.elim ((by decide : (4:Nat)%7≠0) (seven (by decide)))
  · omega

private theorem eightPowerSevenFromIndex {h j : Nat} (hh : h=20892+32256*j) :
    2^h%7=1 := by
  have H : h=3*(h/3) := by omega
  have pow (n : Nat) : 8^n%7=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  conv => lhs; rw [H,Nat.pow_mul]
  exact pow _

/-- Strengthen the lower-depth authentic-source cuts using fixed
phase residues of the adjacent anchor rather than a finite scan. -/
theorem nineG12AdjacentEightOneFarRefinedCuts
    {h j i b v y p U W old c r g x s : Nat}
    (hh : h=20892+32256*j)
    (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (route : TwoFarSource b 2 i 0 8 v y)
    (hc : c=1 ∨ c=2) (oldReach : CounterReach old c)
    (source : EightEarlierOneFar old c r g x s)
    (endStep : step x s=some (b,2)) :
    r+2=h ∧ g<h ∧ EightLowScaleBound h g c ∧
    (g%3=1 → (c=1 ∧ g%7=5) ∨ (c=2 ∧ g%7=0)) ∧
    ((c=1 ∧ 11≤g ∧ (g%24=11 ∨ g%8=5)) ∨
     (c=2 ∧ 8≤g ∧ g%4=0 ∧ g%16≠if j%2=0 then 4 else 12)) := by
  obtain ⟨rd,gh,size,lower⟩ := nineG12AdjacentEightOneFarOriginCuts hh dep hu pFrom pm e route
    hc oldReach source endStep
  obtain ⟨_,out,sx,su,even⟩ := nineG12AdjacentEightOneFarOriginLow hh dep hu pFrom pm e route
    hc oldReach source endStep
  obtain ⟨V,anchor,_,_,_,_⟩ := nineG12OlderAdjacentEightNoDirectAncestor hh dep hu pFrom pm e route
  have VM := eightAnchorModEight hh dep hu pFrom pm anchor route
  have xf : x+2=V := by clear hu e pFrom route; omega
  obtain ⟨gp,reach,mass,Z,zp,prod,eq⟩ := eightEarlierOneFarData xf VM source oldReach
  have L := eightAnchorLinear dep anchor route
  have M := nineG12MiddleMass pFrom pm e
  have V7 := eightOldAnchorModSeven hh hu e M L
  have P7 := eightPowerSevenFromIndex hh
  have seven (g3 : g%3=1) := eightLowerSevenGate rd hc P7 V7 g3 prod eq
  refine ⟨rd,gh,size,seven,?_⟩
  rcases lower with ⟨rfl,long,gA|gB⟩|⟨rfl,long,g4⟩
  · have v3 := eightOldAnchorModThree hh dep hu pFrom pm e anchor route
    have h3 : h%3=0 := by clear hu e pFrom route; omega
    have h8 : h%8=4 := by clear hu e pFrom route; omega
    have X3 := adjacentMiddleParentModThree reach VM xf sx even
    exact Or.inl ⟨rfl,long,Or.inl (eightPhaseOneLowerModTwentyFour rd h8 h3 VM v3 long gA
      mass prod X3 oldReach)⟩
  · exact Or.inl ⟨rfl,long,Or.inr gB⟩
  · have V16 := eightOldAnchorModSixteen hh dep hu pFrom pm anchor route
    have H16 : h%16=12 := by clear hu e pFrom route; omega
    have sevenTwo (g3 : g%3=1) : g%7=0 := by
      rcases seven g3 with bad|ok
      · exact False.elim ((by decide : (2:Nat)≠1) bad.1)
      · exact ok.2
    exact Or.inr ⟨rfl,eightPhaseTwoMinEight long g4 sevenTwo,g4,
      eightPhaseTwoLowerModSixteen rd H16 V16 long mass prod oldReach⟩

#print axioms eightOldAnchorModSixteen
#print axioms eightOldAnchorModThree
#print axioms nineG12AdjacentEightOneFarRefinedCuts
end BB6.F321
