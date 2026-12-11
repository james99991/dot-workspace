import F321G12TwoFarAdjacent

set_option maxRecDepth 8192
set_option maxHeartbeats 450000
namespace BB6.F321

private theorem adjacentG12MiddleV16 {h j p v U W : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (pm : p=4*v+6) : v%16=6 := by
  have Ures := nineUres hh hu
  clear hu
  omega

private theorem phaseTwoNotOddAnchor {b : Nat} (b6 : b%16=6) :
    ¬ CounterReach b 2 :=
  noAuthenticEvenSecondOddValuation (k:=1) (q:=b/16) (by decide)
    (by change b+2=2*(4*(2*(b/16)+1)); omega)

private theorem adjacentMassFour {h i b v y : Nat}
    (dep : i+1=h) (h16 : h%16=12) (v16 : v%16=6) (y16 : (y+3)%16=0)
    (mass : b+2+i+0+4+12=v+y) : b%16=6 := by omega

/-- The higher phase-two adjacent g=4 branch is impossible at every
lift, independently of the finite modular certificates. -/
theorem nineG12OlderAdjacentPhaseTwoNoFour {h j p v y U W i b : Nat}
    (hh : h=20892+32256*j) (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (route : TwoFarSource b 2 i 0 4 v y) :
    ¬ CounterReach b 2 := by
  obtain ⟨_,Z,_,_,prod,_,_,mass⟩ := twoFarSourceCoordinates route
  have V := adjacentG12MiddleV16 hh hu pFrom pm
  have H : h%16=12 := by clear hu pFrom; omega
  have Y : (y+3)%16=0 := by
    change y+3=16*_ at prod
    rw [prod,Nat.mul_mod_right]
  exact phaseTwoNotOddAnchor (adjacentMassFour dep H V Y mass)

/-- A verified higher adjacent phase-two source can only be g=8;
its g=4 sibling cannot be revived by changing the index. -/
theorem nineG12OlderAdjacentPhaseTwoOnlyEight {h j p v y U W i g b : Nat}
    (hh : h=20892+32256*j) (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*W=8*2^h+60)
    (older : CounterReach v y) (previous : CounterReach b 2)
    (route : TwoFarSource b 2 i 0 g v y) :
    g=8 := by
  rcases nineG12OlderAdjacentPhaseTwoFourOrEight hh dep hu pFrom mid e older previous route with g4|g8
  · subst g
    exact False.elim (nineG12OlderAdjacentPhaseTwoNoFour hh dep hu pFrom mid.1 route previous)
  · exact g8

private theorem eightAnchorBounds {h i b v y R Z U W : Nat}
    (dep : i+1=h) (pow : 1000*(h+1000)<2^h)
    (mid : 12*v+W+3*h+27=8*2^h)
    (prod : y+3=256*Z)
    (last : 4*R+48=3*(v+2)+3*(y+3)+Z)
    (first : 20*2^i+66=R+3*(v+2)+3*(y+3))
    (mass : b+2+i+20=v+y) (anchor : b+2=4*U) :
    5*2^h<8*U ∧ 3*U<2*2^h := by
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have E : 3841*(v+2+(y+3))=(v+2)+10240*2^h+79872 := by
    clear pow mid mass anchor
    omega
  have Sum : v+2+(y+3)=4*U+(h+24) := by
    clear pow mid prod last first P E
    omega
  rw [Sum,Nat.mul_add,←Nat.mul_assoc 3841 4] at E
  change 15364*U+3841*(h+24)=(v+2)+10240*2^h+79872 at E
  have vcap : v+2<2^h := by
    clear E Sum last first mass anchor P
    omega
  clear mid last first prod Sum P mass anchor
  omega

private theorem adjacentDirectBandDepth {h g c U X : Nat}
    (hc : c=1 ∨ c=2)
    (lo : 5*2^h<8*U) (hi : 3*U<2*2^h)
    (band : DirectBand 0 U X) (x : X=(c+3)*2^g) : g+2=h := by
  unfold DirectBand at band
  simp at band
  have xl : 5*2^h<8*X := by omega
  have xh : X<2*2^h := by omega
  have Glo : h≤g+2 := by
    by_cases q : g+3≤h
    · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rw [Nat.pow_add] at R
      change 2^g*8≤2^h at R
      rcases hc with rfl|rfl <;> omega
    · omega
  have Ghi : g+1<h := by
    by_cases q : h≤g+1
    · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rw [Nat.pow_succ] at R
      rcases hc with rfl|rfl <;> omega
    · omega
  omega

private theorem adjacentEightNoDirectCounter {h U p c g X : Nat}
    (hm : 4≤h) (h4 : h%4=0) (Um : U%4=1)
    (lo : 5*2^h<8*U) (hi : 3*U<2*2^h)
    (old : DirectSource p c g 0 U X) :
    ¬ CounterReach p c := by
  obtain ⟨hc,_,x,par,mass,band⟩ := old
  have dep := adjacentDirectBandDepth hc lo hi band x
  rcases hc with rfl|rfl
  · simp only [ite_true] at par
    omega
  · obtain ⟨t,ht⟩ := scaleDvd (h:=g) (m:=2) (by omega)
    change 2^g=4*t at ht
    have X4 : X%4=0 := by rw [x,ht,Nat.mul_left_comm,Nat.mul_mod_right]
    have p4 : p%4=0 := by omega
    exact noAuthenticEvenSecondOddValuation (k:=0) (q:=p/4) (by decide)
      (by change p+2=2*(1*(2*(p/4)+1)); omega)

private theorem eightAnchorSplit {b : Nat} (A : (b+2)%16=4) :
    b+2=4*((b+2)/4) ∧ ((b+2)/4)%4=1 := by omega

private theorem normalizeEightFirst {i R v y : Nat}
    (F : 4*((2+3)*2^i)+3*8+3*0+42=R+3*(v+2)+3*(y+3)) :
    20*2^i+66=R+3*(v+2)+3*(y+3) := by
  change 4*(5*2^i)+24+0+42=R+3*(v+2)+3*(y+3) at F
  rw [←Nat.mul_assoc 4 5] at F
  omega

private theorem normalizeEightMass {b i v y : Nat}
    (M : b+2+i+0+8+12=v+y) : b+2+i+20=v+y := by omega

private theorem normalizeEightLast {R v y Z : Nat}
    (L : 4*(2^0*R)+3*8+24=3*(v+2)+3*(y+3)+Z) :
    4*R+48=3*(v+2)+3*(y+3)+Z := by
  simpa only [Nat.pow_zero,Nat.one_mul] using L

private theorem eightIndexMod4 {h : Nat} (H : h%16=12) : h%4=0 := by omega

/-- The remaining g=8 higher adjacent phase-two branch cannot be fed
by a direct earlier reset source (the zero-Far branch of DirectSource). -/
theorem nineG12OlderAdjacentEightNoDirectAncestor {h j i b v y p U W : Nat}
    (hh : h=20892+32256*j)
    (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (route : TwoFarSource b 2 i 0 8 v y) :
    ∃ Uold, b+2=4*Uold ∧ Uold%4=1 ∧ 5*2^h<8*Uold ∧ 3*Uold<2*2^h ∧
      ¬ ∃ old c g X, CounterReach old c ∧ DirectSource old c g 0 Uold X := by
  obtain ⟨R,Z,_,_,prod,last,first,mass⟩ := twoFarSourceCoordinates route
  have Y : (y+3)%16=0 := by
    change y+3=256*Z at prod
    rw [prod,show (256:Nat)=16*16 by decide,Nat.mul_assoc,Nat.mul_mod_right]
  have V := adjacentG12MiddleV16 hh hu pFrom pm
  have H : h%16=12 := by clear hu e pFrom; omega
  have A : (b+2)%16=4 := by clear hu e pFrom last first; omega
  let Uold := (b+2)/4
  have split := eightAnchorSplit A
  have Ubad : Uold%4=1 := split.2
  have balance : b+2=4*Uold := split.1
  have hm : 32≤h := by clear hu e pFrom last first; omega
  obtain ⟨lo,hi⟩ := eightAnchorBounds dep (powerDominates hm)
    (nineG12MiddleMass pFrom pm e) prod
    (normalizeEightLast last) (normalizeEightFirst first) (normalizeEightMass mass) balance
  refine ⟨Uold,balance,Ubad,lo,hi,?_⟩
  rintro ⟨old,c,g,X,rp,ds⟩
  exact adjacentEightNoDirectCounter (Nat.le_trans (by decide : 4≤32) hm)
    (eightIndexMod4 H) Ubad lo hi ds rp

#print axioms nineG12OlderAdjacentEightNoDirectAncestor
#print axioms nineG12OlderAdjacentPhaseTwoNoFour
#print axioms nineG12OlderAdjacentPhaseTwoOnlyEight
end BB6.F321
