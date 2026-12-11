import F321G12AdjacentEightResidues

set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace BB6.F321

/-- A previous reset-shaped state, a High block, one Far, and a High
block, ending at a potential parent of the higher adjacent anchor. -/
def EightEarlierOneFar (old c r g x s : Nat) : Prop :=
  ∃ a d f e : Nat,
    (∀ t<r, highBlockGood old c t) ∧ run r (old,c)=some (a,d) ∧
    3*a+1≤d ∧ f=4*a+6 ∧ e=d-3*a ∧
    (∀ t<g, highBlockGood f e t) ∧ run g (f,e)=some (x,s)

private theorem eightEarlierHighMass {n a d A D : Nat}
    (good : ∀ t<n, highBlockGood a d t)
    (out : run n (a,d)=some (A,D)) : A+D=a+d+n := by
  have H := highGuardBlock n a d good
  dsimp only at H
  rw [out] at H
  simp only [Option.some.injEq,Prod.mk.injEq] at H
  omega

theorem eightEarlierOneFarData {old c r g x s V : Nat}
    (xForm : x+2=V) (vm : V%8=1)
    (source : EightEarlierOneFar old c r g x s)
    (reach : CounterReach old c) :
    0<g ∧ CounterReach x s ∧ old+c+r+g+11=V+(s+3) ∧
    ∃ Z, 4≤Z ∧ s+3=2^g*Z ∧ 3*V+3*(s+3)+Z=4*((c+3)*2^r)+3*g+24 := by
  rcases source with ⟨a,d,f,e,preH,preOut,ff,fe,ee,postH,postOut⟩
  have gp : 0<g := by
    by_cases q : g=0
    · subst g
      simp only [run,Option.some.injEq,Prod.mk.injEq] at postOut
      omega
    · omega
  have F : step a d=some (f,e) := by
    unfold step
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left ff,fe,ee]
  have pre := counterRunReach r old c a d reach preOut
  have X := counterRunReach g f e x s (.next pre F) postOut
  have P := eightEarlierHighMass preH preOut
  have Q := eightEarlierHighMass postH postOut
  have M : old+c+r+g+11=V+(s+3) := by omega
  have post : run g (f,e)=some (V-2,(s+3)-3) := by
    rw [←xForm,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact postOut
  exact ⟨gp,X,M,oneFarEquation (U:=V) (X:=s+3) preH preOut ff ⟨fe,ee⟩ postH post
    (xForm ▸ Nat.le_add_left 2 x) (Nat.le_add_left 3 s)⟩

private theorem adjacentMiddleParentIndices {h i c g V X Z : Nat}
    (P : 1000*(h+1000)<2^h) (hc : c=1 ∨ c=2)
    (vlo : 5*2^h<8*V) (vhi : 3*V<2*2^h) (gh : g<h)
    (mid : V+3≤X ∧ X+3≤3*V) (zle : Z≤X)
    (eq : 3*V+3*X+Z=4*((c+3)*2^i)+3*g+24) :
    i+2=h ∨ (i+1=h ∧ c=1) := by
  have Plo : 3*2^h<4*((c+3)*2^i) := by omega
  have Phi : 4*((c+3)*2^i)<10*2^h := by omega
  have L : h≤i+2 := by
    by_cases q : i+3≤h
    · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rw [Nat.pow_add] at R
      change 2^i*8≤2^h at R
      rcases hc with rfl|rfl <;> omega
    · omega
  have H : i<h := by
    by_cases q : h≤i
    · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rcases hc with rfl|rfl <;> omega
    · omega
  by_cases q : i+2=h
  · exact Or.inl q
  · have D : i+1=h := by omega
    have E : 2^h=2^i*2 := by rw [←D,Nat.pow_succ]
    rcases hc with rfl|rfl
    · exact Or.inr ⟨D,rfl⟩
    · omega

theorem adjacentMiddleParentModThree {x s V : Nat}
    (auth : CounterReach x s) (Vodd : V%8=1) (xf : x+2=V)
    (sx : x+2≤s) (even : (s-x)%2=0) :
    (s+3)%3=2 := by
  have pol := authenticCounterPolarity auth
  unfold CounterPolarity at pol
  omega

private theorem adjacentMiddleParentHighEven {h i g V X Z : Nat}
    (ha : h%2=0) (dep : i+1=h) (X3 : X%3=2)
    (prod : X=2^g*Z)
    (eq : 3*V+3*X+Z=4*(4*2^i)+3*g+24) :
    g%2=0 := by
  have zi : Z%3=(4*2^i)%3 := by clear prod; omega
  have io : i%2≠0 := by omega
  rw [prod,Nat.mul_mod (2^g) Z 3,powerTwoModThree g,zi,Nat.mul_mod 4 (2^i) 3,
    powerTwoModThree i,if_neg io] at X3
  by_cases ge : g%2=0
  · exact ge
  · simp [ge] at X3

private theorem adjacentMiddleParentHighShort {h i g v V X Z : Nat}
    (dep : i+1=h)
    (vHi : 3*(v+2)<2*2^h)
    (anchor : 15364*V+3841*(h+24)=(v+2)+10240*2^h+79872)
    (vUpper : 3*V<2*2^h) (mid : X+3≤3*V)
    (prod : X=2^g*Z)
    (eq : 3*V+3*X+Z=4*(4*2^i)+3*g+24) :
    g≤10 := by
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have L : 8*2^h+3*g+33≤12*V+Z := by clear anchor prod; omega
  have Zlo : 6*2^h<3841*Z := by clear eq P prod; omega
  by_cases q : 11≤g
  · have M := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
    change 2048*Z≤2^g*Z at M
    rw [←prod] at M
    clear prod anchor eq P
    omega
  · omega

private theorem adjacentEarlierNoSeed {old r x s g : Nat}
    (rpos : 0<r) (source : EightEarlierOneFar old 1 r g x s) : old≠1 := by
  rcases source with ⟨a',d',f,e,preH,_⟩
  have H := preH 0 rpos
  simp [highBlockGood] at H
  omega

private theorem adjacentMiddleHighResidues {old h i g V X Z : Nat}
    (oldNotSeed : old≠1) (oldReach : CounterReach old 1)
    (h8 : h%8=4) (dep : i+1=h) (vm : V%8=1)
    (gp : 0<g) (ge : g%2=0) (gs : g≤10)
    (prod : X=2^g*Z) (eq : 3*V+3*X+Z=4*(4*2^i)+3*g+24)
    (mass : old+1+i+g+11=V+X) :
    g=4 ∨ g=10 := by
  have ar := phaseOneAuthenticResidues oldReach
  by_cases gt : 3≤g
  · obtain ⟨z,hz⟩ := scaleDvd (h:=g) (m:=3) gt
    change 2^g=8*z at hz
    have modx : X%8=0 := by rw [prod,hz,Nat.mul_assoc,Nat.mul_mod_right]
    clear eq prod
    omega
  · have two : g=2 := by omega
    subst g
    change X=4*Z at prod
    have zo : Z%2=1 := by omega
    omega

private theorem adjacentMiddleVUpper {h v W : Nat}
    (mass : 12*v+W+3*h+27=8*2^h) :
    3*(v+2)<2*2^h := by omega

private theorem adjacentMiddleScales {h j v U W : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (e : 3*U+12289*W=8*2^h+60) (mass : 12*v+W+3*h+27=8*2^h) :
    1000*(h+1000)<2^h ∧ 3*(v+2)<2*2^h ∧ h%2=0 ∧ h%3=0 ∧ h%8=4 := by
  have hm : 32≤h := by clear hu e mass; omega
  refine ⟨powerDominates hm,?_,?_,?_,?_⟩
  · exact adjacentMiddleVUpper mass
  · clear hu e mass; omega
  · clear hu e mass; omega
  · clear hu e mass; omega

-- Close the higher initial-depth Middle branch without bounding
-- the index: after the authentic High residue cut, only g=4 or 10
-- remain, and both are impossible modulo seven.
theorem nineG12AdjacentEightOneFarMiddleLow {h j i b v y p U W old c r g x s : Nat}
    (hh : h=20892+32256*j) (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (route : TwoFarSource b 2 i 0 8 v y)
    (hc : c=1 ∨ c=2) (oldReach : CounterReach old c)
    (source : EightEarlierOneFar old c r g x s)
    (output : b=4*x+6) (sx : x+2≤s) (su : s≤3*x) (even : (s-x)%2=0) :
    r+2=h := by
  obtain ⟨V,anchor,_,vlo,vhi,_⟩ :=
    nineG12OlderAdjacentEightNoDirectAncestor hh dep hu pFrom pm e route
  have L := eightAnchorLinear dep anchor route
  have VM := eightAnchorModEight hh dep hu pFrom pm anchor route
  have M := nineG12MiddleMass pFrom pm e
  obtain ⟨P,vHi,h2,h3,h8⟩ := adjacentMiddleScales hh hu e M
  have V7 := eightOldAnchorModSeven hh hu e M L
  have xf : x+2=V := by
    clear hu pFrom e route L M
    omega
  obtain ⟨gp,reach,mass,Z,zp,prod,eq⟩ := eightEarlierOneFarData xf VM source oldReach
  have xm : V+3≤s+3 ∧ s+3+3≤3*V := by
    clear hu pFrom e route L M
    omega
  have xh : s+3<2*2^h := by
    clear hu pFrom e route L M
    omega
  have gh : g<h := by
    by_cases q : h≤g
    · have R := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
      have S := Nat.mul_le_mul_left (2^h) zp
      rw [←prod] at R
      clear hu pFrom e route L M
      omega
    · exact Nat.lt_of_not_ge q
  have zle := Nat.mul_le_mul_right Z (show 1≤2^g from Nat.pow_pos (by decide))
  rw [Nat.one_mul,←prod] at zle
  rcases adjacentMiddleParentIndices P hc vlo vhi gh xm zle eq with low|⟨high,rfl⟩
  · exact low
  · exfalso
    have X3 := adjacentMiddleParentModThree reach VM xf sx even
    have ge := adjacentMiddleParentHighEven h2 high X3 prod eq
    have gs := adjacentMiddleParentHighShort high vHi L vhi xm.2 prod eq
    have rp : 0<r := by clear hu pFrom e route L M; omega
    have notSeed := adjacentEarlierNoSeed rp source
    have GG := adjacentMiddleHighResidues notSeed oldReach h8 high VM gp ge gs prod eq mass
    have pow : 2^h=2^r*2 := by rw [←high,Nat.pow_succ]
    have Q : 3*V+3*(s+3)+Z=8*2^h+3*g+24 := by
      clear hu pFrom e route L M
      omega
    exact eightMiddleHighBadSeven h3 V7 GG prod Q

#print axioms nineG12AdjacentEightOneFarMiddleLow
end BB6.F321
