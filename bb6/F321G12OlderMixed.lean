import F321OlderReset

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem middleOneFarPowers {c i g v y W Z h : Nat}
    (hc : c=1 ∨ c=2)
    (hmin : 32≤h)
    (mass : 12*v+W+3*h+27=8*2^h)
    (wlo : 4*2^h<12289*W) (whi : 12289*W≤8*2^h+60)
    (ym : v<y ∧ y≤3*v)
    (zp : 4≤Z) (pr : y+3=2^g*Z)
    (eq : 3*(v+2)+3*(y+3)+Z=4*((c+3)*2^i)+3*g+24) :
    i+2=h ∨ (i+1=h ∧ c=1 ∧ g≤12) := by
  have P := powerDominates hmin
  have w : 1000*W<2^h := by omega
  have Plo : 5*2^h<8*v := by omega
  have XHi : y+3<2*2^h := by omega
  have ZHi : Z≤y+3 := by
    have H := Nat.mul_le_mul_right Z (show 1≤2^g from Nat.pow_pos (by decide))
    rwa [Nat.one_mul,←pr] at H
  have gHi : g<h := by
    by_cases C : h≤g
    · have X := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) C)
      have Y := Nat.mul_le_mul_left (2^h) zp
      rw [←pr] at X
      omega
    · omega
  have lower : h≤i+2 := by
    by_cases q : i+3≤h
    · have m := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rw [Nat.pow_add] at m
      change 2^i*8≤2^h at m
      rcases hc with rfl|rfl <;> simp only [show (1:Nat)+3=4 by decide,show (2:Nat)+3=5 by decide] at eq
      · clear pr
        omega
      · clear pr
        omega
    · omega
  have Upper : 3*(v+2)+3*(y+3)+Z<10*2^h := by
    clear pr eq
    omega
  have upper : i<h := by
    by_cases q : h≤i
    · have m := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rcases hc with rfl|rfl <;> simp only [show (1:Nat)+3=4 by decide,show (2:Nat)+3=5 by decide] at eq
      · clear pr
        omega
      · clear pr
        omega
    · omega
  by_cases q : i+2=h
  · exact Or.inl q
  · have E : i+1=h := by omega
    have H : 2^h=2^i*2 := by rw [←E,Nat.pow_succ]
    have c1 : c=1 := by
      rcases hc with rfl|rfl
      · rfl
      · change 3*(v+2)+3*(y+3)+Z=4*(5*2^i)+3*g+24 at eq
        clear pr
        omega
    subst c
    change 3*(v+2)+3*(y+3)+Z=4*(4*2^i)+3*g+24 at eq
    have wl : W<Z := by clear pr; omega
    have Wb : 2^h<4096*W := by clear pr; omega
    refine Or.inr ⟨E,rfl,?_⟩
    by_cases t : 13≤g
    · have M := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) t)
      change 8192*Z≤2^g*Z at M
      rw [←pr] at M
      clear pr
      omega
    · omega

/-- The older one-Far route either starts its High block at
h-2, or is a phase-one route one move longer with a short tail. -/
theorem nineG12OlderOneFarPowerCut {h j p v y U W c i g Z : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60)
    (hc : c=1 ∨ c=2) (zp : 4≤Z) (prod : y+3=2^g*Z)
    (hf : 3*(v+2)+3*(y+3)+Z=4*((c+3)*2^i)+3*g+24) :
    i+2=h ∨ (i+1=h ∧ c=1 ∧ g≤12) := by
  have hm : 32≤h := by clear hu e hf prod; omega
  have ub := nineUBounds hu (powerDominates hm)
  clear hu
  exact middleOneFarPowers hc hm (nineG12MiddleMass pFrom mid.1 e)
    (by omega) (by omega) ⟨mid.2.1,mid.2.2⟩ zp prod hf


theorem olderPhaseParity {c i g U X Y : Nat}
    (hc : c=1 ∨ c=2) (xo : X%3=1) (prod : X=2^g*Y)
    (eq : 3*U+3*X+Y=4*((c+3)*2^i)+3*g+24) :
    if c=1 then (i+g)%2=0 else (i+g)%2=1 := by
  have E : Y%3=((c+3)*2^i)%3 := by omega
  rw [prod,Nat.mul_mod (2^g) Y 3,powerTwoModThree g,E,Nat.mul_mod (c+3) (2^i) 3,powerTwoModThree i] at xo
  rcases hc with rfl|rfl <;> by_cases gi : g%2=0 <;> by_cases ii : i%2=0 <;>
    simp [gi,ii] at xo ⊢ <;> omega

/-- If the older reset interval with one Far takes the higher
of the two possible initial High depths, only the terminal
High lengths 3 and 11 survive. -/
theorem nineG12OlderOneFarTailCut {h j p v y U W c i g Z b : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*W=8*2^h+60)
    (older : CounterReach v y)
    (hc : c=1 ∨ c=2) (zp : 4≤Z) (prod : y+3=2^g*Z)
    (hf : 3*(v+2)+3*(y+3)+Z=4*((c+3)*2^i)+3*g+24)
    (bmass : b+c+i+g+11=v+2+(y+3))
    (previous : CounterReach b c) (even : b%2=0) :
    i+2=h ∨ (i+1=h ∧ c=1 ∧ (g=3 ∨ g=11)) := by
  have R := nineG12PhaseOneMod24 hh hu pFrom e
  have Ures := nineUres hh hu
  have V6 : v%6=0 := by clear hu e pFrom hf; omega
  have V8 : v%8=6 := by clear hu e hf prod; omega
  have Pol := authenticCounterPolarity older
  unfold CounterPolarity at Pol
  have yPhase : (y+3)%3=1 := by clear hu e pFrom hf prod; omega
  have G := nineG12OlderOneFarPowerCut hh hu pFrom ⟨mid.1,mid.2.1,mid.2.2.1⟩ e hc zp prod hf
  rcases G with small|⟨idx,rfl,gmax⟩
  · exact Or.inl small
  have phase := olderPhaseParity hc yPhase prod hf
  simp only [ite_true] at phase
  have gOdd : g%2=1 := by clear hu e pFrom hf prod; omega
  have BB := phaseOneAuthenticResidues previous
  have h8 : h%8=4 := by clear hu e pFrom hf prod; omega
  have h3 : h%3=0 := by clear hu e pFrom hf prod; omega
  refine Or.inr ⟨idx,rfl,?_⟩
  by_cases g1 : g=1
  · have P : 2^h=2^i*2 := by rw [←idx,Nat.pow_succ]
    have X : y+3=2*Z := by rw [prod,g1]
    have Q : 3*(v+2)+7*Z=8*2^h+27 := by
      rw [g1,show (1:Nat)+3=4 by decide] at hf
      clear hu e pFrom prod
      omega
    have Zm : Z%4=1 := by
      clear hu e pFrom hf prod
      omega
    clear hu e pFrom hf prod
    omega
  · have x8 : (y+3)%8=0 := by
      obtain ⟨z,hz⟩ := scaleDvd (h:=g) (m:=3) (by clear hu e pFrom hf prod; omega)
      change 2^g=8*z at hz
      rw [prod,hz,Nat.mul_assoc,Nat.mul_mod_right]
    have b8 : (b+g)%8=1 := by clear hu e pFrom hf prod; omega
    have b3 : (b+g)%3=1 := by clear hu e pFrom hf prod; omega
    clear hu e pFrom hf prod
    omega



#print axioms nineG12OlderOneFarTailCut
#print axioms nineG12OlderOneFarPowerCut
end BB6.F321
