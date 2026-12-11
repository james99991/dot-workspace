import F321G12AdjacentEightLowLedger

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

/-- Among one-Far earlier intervals, no Far parent or higher
Middle parent of the adjacent anchor survives. -/
theorem nineG12AdjacentEightOneFarOriginLow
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
    r+2=h ∧ b=4*x+6 ∧ x+2≤s ∧ s≤3*x ∧ (s-x)%2=0 := by
  unfold step at endStep
  split at endStep
  · simp only [Option.some.injEq,Prod.mk.injEq] at endStep
    omega
  · split at endStep
    · contradiction
    · split at endStep
      · simp at endStep
      · split at endStep
        · rename_i ff
          simp only [Option.some.injEq,Prod.mk.injEq] at endStep
          rcases source with ⟨a,d,f,e',preH,preOut,fs,fe,ee,postH,postOut⟩
          exact False.elim (nineG12AdjacentEightNoOneFarBeforeFarParent hh dep hu pFrom pm e route
            hc preH preOut fs ⟨fe,ee⟩ postH postOut endStep.1.symm endStep.2)
        · split at endStep
          · rename_i evenGap
            simp only [Option.some.injEq,Prod.mk.injEq] at endStep
            have sb : x+2≤s := by omega
            have sh : s≤3*x := by omega
            exact ⟨nineG12AdjacentEightOneFarMiddleLow hh dep hu pFrom pm e route hc oldReach source
              endStep.1.symm sb sh evenGap,endStep.1.symm,sb,sh,evenGap⟩
          · simp at endStep

private theorem eightLowerOneFarParity {h r c g V X Z : Nat}
    (dep : r+2=h) (h2 : h%2=0) (phase : c=1 ∨ c=2)
    (X3 : X%3=2) (prod : X=2^g*Z)
    (eq : 3*V+3*X+Z=4*((c+3)*2^r)+3*g+24) :
    (c=1 ∧ g%2=1) ∨ (c=2 ∧ g%2=0) := by
  have Z3 : Z%3=((c+3)*2^r)%3 := by clear prod; omega
  have r2 : r%2=0 := by omega
  rw [prod,Nat.mul_mod (2^g) Z 3,powerTwoModThree g,Z3,Nat.mul_mod (c+3) (2^r) 3,
    powerTwoModThree r,if_pos r2] at X3
  rcases phase with rfl|rfl <;> by_cases ge : g%2=0 <;> simp [ge] at X3 ⊢ <;> omega

private theorem eightLowerPhaseOneLong {h r v V X Z g : Nat}
    (big : 1000000*(h+1000)<2^h)
    (dep : r+2=h) (gh : g<h) (odd : g%2=1)
    (ulo : 5*2^h<8*V) (vlo : 3*2^h<6*(v+2))
    (L : 15364*V+3841*(h+24)=(v+2)+10240*2^h+79872)
    (xm : V+3≤X)
    (prod : X=2^g*Z)
    (eq : 3*V+3*X+Z=4*(4*2^r)+3*g+24) :
    11≤g := by
  have P : 2^h=2^r*4 := by rw [←dep,Nat.pow_add] <;> rfl
  have U : 6*V+Z≤4*2^h+3*g+15 := by clear prod; omega
  have S : 15364*Z+6*(v+2)≤16*2^h+46092*g+23046*h+304332 := by
    clear prod eq P
    omega
  have Zhi : 1024*Z<2^h := by clear prod eq P L; omega
  by_cases q : g≤9
  · have R := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
    change 2^g*Z≤512*Z at R
    rw [←prod] at R
    clear eq P L
    omega
  · omega

private theorem eightLowerPhaseOneModEight {h r old g V X Z : Nat}
    (dep : r+2=h) (h8 : h%8=4) (vm : V%8=1) (gmin : 11≤g)
    (mass : old+1+r+g+11=V+X) (prod : X=2^g*Z)
    (oldR : CounterReach old 1) (odd : g%2=1) :
    g%8=3 ∨ g%8=5 := by
  obtain ⟨q,hq⟩ := scaleDvd (h:=g) (m:=3) (by omega)
  change 2^g=8*q at hq
  have X8 : X%8=0 := by rw [prod,hq,Nat.mul_assoc,Nat.mul_mod_right]
  have R := phaseOneAuthenticResidues oldR
  omega

private theorem eightLowerPhaseTwoModFour {h r old g V X Z : Nat}
    (dep : r+2=h) (h4 : h%4=0) (vm : V%8=1)
    (gp : 0<g) (ge : g%2=0)
    (mass : old+2+r+g+11=V+X) (prod : X=2^g*Z)
    (oldR : CounterReach old 2) :
    4≤g ∧ g%4=0 := by
  obtain ⟨k,q,_,P⟩ := authenticEvenSecondValuation oldR (by decide)
  have old4 : (old+2)%4=0 := by
    rw [P,Nat.pow_succ,show (4^k*4)*(2*q+1)=4*(4^k*(2*q+1)) by ac_rfl,Nat.mul_mod_right]
  obtain ⟨t,ht⟩ := scaleDvd (h:=g) (m:=2) (by omega)
  change 2^g=4*t at ht
  have X4 : X%4=0 := by rw [prod,ht,Nat.mul_assoc,Nat.mul_mod_right]
  clear P
  omega

private theorem eightPowTwoSevenOne {g : Nat} (g3 : g%3=1) : 2^g%7=2 := by
  have h : g=3*(g/3)+1 := by omega
  have E (n : Nat) : 8^n%7=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  conv => lhs; rw [h,Nat.pow_succ,Nat.pow_mul]
  change ((8^(g/3))*2)%7=2
  rw [Nat.mul_mod,E]

theorem eightLowerSevenGate {h r c g V X Z : Nat}
    (dep : r+2=h) (hc : c=1 ∨ c=2) (P7 : 2^h%7=1) (V7 : V%7=5)
    (g3 : g%3=1) (prod : X=2^g*Z)
    (eq : 3*V+3*X+Z=4*((c+3)*2^r)+3*g+24) :
    (c=1 ∧ g%7=5) ∨ (c=2 ∧ g%7=0) := by
  have P : 2^h=2^r*4 := by rw [←dep,Nat.pow_add] <;> rfl
  have XZ : (X%7)=(2*(Z%7))%7 := by
    rw [prod,Nat.mul_mod,eightPowTwoSevenOne g3]
  have Z7 : (3*X+Z)%7=0 := by
    rw [Nat.add_mod (3*X) Z,Nat.mul_mod 3 X,XZ]
    omega
  rcases hc with rfl|rfl
  · exact Or.inl ⟨rfl,by omega⟩
  · exact Or.inr ⟨rfl,by omega⟩

/-- The two surviving lower-depth arms have distinct all-scale
residue cuts and the same type of moving size inequality. -/
theorem nineG12AdjacentEightOneFarOriginCuts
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
    ((c=1 ∧ 11≤g ∧ (g%8=3 ∨ g%8=5)) ∨ (c=2 ∧ 4≤g ∧ g%4=0)) := by
  obtain ⟨rd,out,sx,su,even⟩ := nineG12AdjacentEightOneFarOriginLow hh dep hu pFrom pm e route
    hc oldReach source endStep
  obtain ⟨V,anchor,_,vlo,vhi,_⟩ := nineG12OlderAdjacentEightNoDirectAncestor hh dep hu pFrom pm e route
  have L := eightAnchorLinear dep anchor route
  have VM := eightAnchorModEight hh dep hu pFrom pm anchor route
  have xf : x+2=V := by clear hu e pFrom route L; omega
  obtain ⟨gp,reach,mass,Z,zp,prod,eq⟩ := eightEarlierOneFarData xf VM source oldReach
  have xh : s+3<2*2^h := by clear hu e pFrom route L; omega
  have gh : g<h := by
    by_cases q : h≤g
    · have R := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
      have S := Nat.mul_le_mul_left (2^h) zp
      rw [←prod] at R
      clear hu e pFrom route L
      omega
    · exact Nat.lt_of_not_ge q
  have led := nineG12AdjacentEightLowOneFarLedger dep anchor hu pFrom pm e route rd hc prod eq
  have size := eightLowOneFarMovingBound hc gp (Nat.le_of_lt gh) led
  have X3 := adjacentMiddleParentModThree reach VM xf sx even
  have h8 : h%8=4 := by clear hu e pFrom route L; omega
  have h2 : h%2=0 := by clear hu e pFrom route L; omega
  have par := eightLowerOneFarParity rd h2 hc X3 prod eq
  refine ⟨rd,gh,size,?_⟩
  rcases par with ⟨rfl,odd⟩|⟨rfl,ge⟩
  · have hmin : 64≤h := by clear hu e pFrom route L; omega
    have big := adjacentAncestryPower hmin
    have small : 1000*W<2^h := by clear hu pFrom route L; omega
    have M := nineG12MiddleMass pFrom pm e
    have VLo : 3*2^h<6*(v+2) := by
      clear hu e pFrom route L
      omega
    have xm : V+3≤s+3 := by clear hu e pFrom route L; omega
    have long := eightLowerPhaseOneLong big rd gh odd vlo VLo L xm prod eq
    exact Or.inl ⟨rfl,long,eightLowerPhaseOneModEight rd h8 VM long mass prod oldReach odd⟩
  · have h4 : h%4=0 := by clear hu e pFrom route L; omega
    exact Or.inr ⟨rfl,eightLowerPhaseTwoModFour rd h4 VM gp ge mass prod oldReach⟩

#print axioms nineG12AdjacentEightOneFarOriginLow
#print axioms nineG12AdjacentEightOneFarOriginCuts
end BB6.F321
