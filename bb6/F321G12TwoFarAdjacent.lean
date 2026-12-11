import F321G12TwoFarCut

set_option maxHeartbeats 350000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem adjacentTwoFarCoordinates {b c i g v y : Nat}
    (route : TwoFarSource b c i 0 g v y) :
    ∃ Z : Nat, 4≤Z ∧ y+3=2^g*Z ∧
      16*((c+3)*2^i)+15*g+192=15*(v+2)+15*(y+3)+Z := by
  obtain ⟨R,Z,_,zp,prod,last,first,_⟩ := twoFarSourceCoordinates route
  refine ⟨Z,zp,prod,?_⟩
  simp only [Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.add_zero] at last first
  omega

private theorem adjacentNoZeroTail {b c i v y : Nat}
    (route : TwoFarSource b c i 0 0 v y) : (v+2)%16=0 := by
  rcases route with ⟨a,d,b',e,A,D,B,E,gi,ri,fa,ba,ea,gk,rk,fA,bA,eA,gg,rg⟩
  simp only [run,Option.some.injEq,Prod.mk.injEq] at rk rg
  omega

private theorem adjacentPowerIndex {h i c : Nat} (hc : c=1 ∨ c=2)
    (lo : 19*2^h<16*((c+3)*2^i)) (hi : 16*((c+3)*2^i)<42*2^h) :
    (i+2=h ∧ c=2) ∨ i+1=h := by
  have lower : h≤i+2 := by
    by_cases q : i+3≤h
    · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rw [Nat.pow_add] at R
      change 2^i*8≤2^h at R
      rcases hc with rfl|rfl <;> omega
    · omega
  have upper : i<h := by
    by_cases q : h≤i
    · have R := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q
      rcases hc with rfl|rfl <;> omega
    · omega
  by_cases q : i+2=h
  · have R : 2^h=2^i*4 := by rw [←q,Nat.pow_add] <;> rfl
    refine Or.inl ⟨q,?_⟩
    rcases hc with rfl|rfl
    · omega
    · rfl
  · exact Or.inr (by omega)

private theorem adjacentMiddleBudget {h i c g v y W Z : Nat}
    (pow : 1000*(h+1000)<2^h) (whi : 1000*W<2^h)
    (mass : 12*v+W+3*h+27=8*2^h) (my : v<y ∧ y≤3*v)
    (zp : 4≤Z) (pr : y+3=2^g*Z)
    (eq : 16*((c+3)*2^i)+15*g+192=15*(v+2)+15*(y+3)+Z) :
    g<h ∧ Z≤y+3 ∧ 19*2^h<16*((c+3)*2^i) ∧ 16*((c+3)*2^i)<42*2^h := by
  have XHi : y+3<2*2^h := by clear eq pr; omega
  have ZHi := Nat.mul_le_mul_right Z (show 1≤2^g from Nat.pow_pos (by decide))
  rw [Nat.one_mul,←pr] at ZHi
  have gHi : g<h := by
    by_cases q : h≤g
    · have a := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
      have b := Nat.mul_le_mul_left (2^h) zp
      rw [←pr] at a
      clear eq
      omega
    · omega
  clear pr
  omega

private theorem adjacentPhaseTwoShort {h i g v y W Z : Nat}
    (dep : i+1=h) (wlo : 2^h<3200*W)
    (mass : 12*v+W+3*h+27=8*2^h) (ym : y≤3*v) (prod : y+3=2^g*Z)
    (eq : 16*(5*2^i)+15*g+192=15*(v+2)+15*(y+3)+Z) :
    g≤10 := by
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have budget : 5*W<Z := by clear prod; omega
  by_cases q : 11≤g
  · have E := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
    change 2048*Z≤2^g*Z at E
    rw [←prod] at E
    clear prod
    omega
  · omega

/-- Adjacent Far moves have different allowed depths: the lower
phase-one arm disappears; the higher phase-two arm has g≤10. -/
theorem nineG12OlderAdjacentTwoFarCut {h j p v y U W c i g b : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v)
    (e : 3*U+12289*W=8*2^h+60)
    (hc : c=1 ∨ c=2)
    (route : TwoFarSource b c i 0 g v y) :
    0<g ∧ g<h ∧ ((i+2=h ∧ c=2) ∨
      (i+1=h ∧ (c=1 ∨ (c=2 ∧ g≤10)))) := by
  have hm : 32≤h := by clear hu e pFrom; omega
  have pow := powerDominates hm
  obtain ⟨_,_,uHi⟩ := nineUBounds hu pow
  have wHi : 1000*W<2^h := by clear hu pFrom; omega
  have wLo : 2^h<3200*W := by clear hu pFrom; omega
  have Ures := nineUres hh hu
  have v16 : v%16=6 := by
    have H := mid.1
    clear hu e mid
    omega
  have gp : 0<g := by
    by_cases q : g=0
    · subst g
      have bad := adjacentNoZeroTail route
      clear hu e pFrom
      omega
    · omega
  have M := nineG12MiddleMass pFrom mid.1 e
  obtain ⟨Z,zp,pr,eq⟩ := adjacentTwoFarCoordinates route
  obtain ⟨gh,_,lo,hi⟩ := adjacentMiddleBudget pow wHi M mid.2 zp pr eq
  refine ⟨gp,gh,?_⟩
  rcases adjacentPowerIndex hc lo hi with low|high
  · exact Or.inl low
  · refine Or.inr ⟨high,?_⟩
    rcases hc with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl,adjacentPhaseTwoShort high wLo M mid.2.2 pr eq⟩

private theorem adjacentTwoFarPhase2Parity {h i g v y Z : Nat}
    (dep : i+1=h) (h2 : h%2=0)
    (Y : (y+3)%3=1) (pr : y+3=2^g*Z)
    (eq : 16*(5*2^i)+15*g+192=15*(v+2)+15*(y+3)+Z) :
    g%2=0 := by
  have E : Z%3=(5*2^i)%3 := by clear pr; omega
  have ip : i%2≠0 := by omega
  rw [pr,Nat.mul_mod (2^g) Z 3,powerTwoModThree g,E,Nat.mul_mod 5 (2^i) 3,
    powerTwoModThree i,if_neg ip] at Y
  by_cases G : g%2=0
  · exact G
  · simp [G] at Y

private theorem adjacentG12MiddleRemainders {h j p v y U W : Nat}
    (hh : h=20892+32256*j)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ (y-v)%2=1)
    (e : 3*U+12289*W=8*2^h+60) (older : CounterReach v y) :
    v%4=2 ∧ (y+3)%3=1 := by
  have Ures := nineUres hh hu
  have R := nineG12PhaseOneMod24 hh hu pFrom e
  have P := authenticCounterPolarity older
  unfold CounterPolarity at P
  clear hu e older
  omega

private theorem adjacentEvenResetMod4 {b : Nat} (previous : CounterReach b 2) :
    (b+2)%4=0 := by
  obtain ⟨k,q,_,P⟩ := authenticEvenSecondValuation previous (by decide)
  rw [P,Nat.pow_succ,show (4^k*4)*(2*q+1)=4*(4^k*(2*q+1)) by ac_rfl,
    Nat.mul_mod_right]

private theorem adjacentShortFourOrEight {i h b g v y : Nat}
    (dep : i+1=h) (h4 : h%4=0) (gp : 0<g) (gg : g≤10) (g2 : g%2=0)
    (v4 : v%4=2) (y4 : (y+3)%4=0)
    (mass : b+2+i+g+12=v+y) (prev : CounterReach b 2) :
    g=4 ∨ g=8 := by
  have B := adjacentEvenResetMod4 prev
  omega

private theorem adjacentLimitPhaseTwo {g h i : Nat} (dep : i+1=h)
    (cut : (i+2=h ∧ (2:Nat)=2) ∨ (i+1=h ∧ ((2:Nat)=1 ∨ (2=2 ∧ g≤10)))) :
    g≤10 := by omega

private theorem adjacentH4 {h j : Nat} (hh : h=20892+32256*j) :
    h%4=0 := by omega

private theorem adjacentMinEven {g : Nat} (gp : 0<g) (g2 : g%2=0) :
    2≤g := by omega

/-- An authentic higher phase-two adjacent predecessor has only
two possible final High lengths. -/
theorem nineG12OlderAdjacentPhaseTwoFourOrEight {h j p v y U W i g b : Nat}
    (hh : h=20892+32256*j) (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W)
    (mid : p=4*v+6 ∧ v<y ∧ y≤3*v ∧ (y-v)%2=1)
    (e : 3*U+12289*W=8*2^h+60)
    (older : CounterReach v y) (previous : CounterReach b 2)
    (route : TwoFarSource b 2 i 0 g v y) :
    g=4 ∨ g=8 := by
  obtain ⟨gp,_,cut⟩ := nineG12OlderAdjacentTwoFarCut hh hu pFrom
    ⟨mid.1,mid.2.1,mid.2.2.1⟩ e (Or.inr rfl) route
  have limit := adjacentLimitPhaseTwo dep cut
  obtain ⟨v4,Y⟩ := adjacentG12MiddleRemainders hh hu pFrom
    ⟨mid.1,mid.2.1,mid.2.2.2⟩ e older
  obtain ⟨Z,_,prod,eq⟩ := adjacentTwoFarCoordinates route
  obtain ⟨_,_,_,_,_,_,_,mass⟩ := twoFarSourceCoordinates route
  have h4 := adjacentH4 hh
  have h2 : h%2=0 := by
    clear hu e pFrom hh mid route older previous
    omega
  have g2 := adjacentTwoFarPhase2Parity (v:=v) (y:=y) (Z:=Z) dep h2 Y prod eq
  have gmin := adjacentMinEven gp g2
  obtain ⟨z,hz⟩ := scaleDvd (h:=g) (m:=2) gmin
  change 2^g=4*z at hz
  have y4 : (y+3)%4=0 := by rw [prod,hz,Nat.mul_assoc,Nat.mul_mod_right]
  exact adjacentShortFourOrEight dep h4 gp limit g2 v4 y4
    (by simpa only [Nat.add_zero] using mass) previous

private theorem adjacentPhaseTwoCastLedger {h i g v y Z : Nat}
    (dep : i+1=h) (prod : y+3=2^g*Z)
    (eq : 16*(5*2^i)+15*g+192=15*(v+2)+15*(y+3)+Z) :
    (15*(2:Int)^g+1)*(Z:Int)+15*((v:Int)+2)=40*(2:Int)^h+15*(g:Int)+192 := by
  have P : 2^h=2^i*2 := by rw [←dep,Nat.pow_succ]
  have N : (15*2^g+1)*Z+15*(v+2)=40*2^h+15*g+192 := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 15 (2^g) Z,←prod]
    omega
  have E := congrArg (fun x : Nat => (x:Int)) N
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at E
  change (15*(2:Int)^g+1)*(Z:Int)+15*((v:Int)+2)=40*(2:Int)^h+15*(g:Int)+192 at E
  exact E

theorem nineG12OlderAdjacentPhaseTwoLedger {h i p v y U W g b : Nat}
    (dep : i+1=h)
    (hu : 258052*U+64513*h+304160=327680*2^h)
    (pFrom : p+h+23=U+4096*W) (pm : p=4*v+6)
    (e : 3*U+12289*W=8*2^h+60)
    (route : TwoFarSource b 2 i 0 g v y) :
    ∃ Z : Nat, (15*2^g+1)*(12684804112*(Z:Int))=
      380549530240*2^h+47568983115*(h:Int)+190272061680*(g:Int)+2483132382924 := by
  obtain ⟨Z,_,prod,eq⟩ := adjacentTwoFarCoordinates route
  have L := adjacentPhaseTwoCastLedger dep prod eq
  have l : (15*(2:Int)^g+1)*(Z:Int)+3*(4*1+1)*((v:Int)+2)=
      40*1*(2:Int)^h+12*1*((g:Int)+0)+168*1+3*(g:Int)+24 := by
    clear hu pFrom pm e route eq prod dep
    omega
  have A := twoFarAffineEliminate (q:=1) (n:=40) (k:=0)
    (scaleCastMass (nineG12MiddleMass pFrom pm e)) (scaleCastU hu) (scaleCastW e) l
  refine ⟨Z,?_⟩
  unfold twoFarD twoFarW at A
  clear hu pFrom pm e route eq prod dep L l
  grind

#print axioms nineG12OlderAdjacentPhaseTwoLedger
#print axioms nineG12OlderAdjacentPhaseTwoFourOrEight
#print axioms adjacentTwoFarCoordinates
#print axioms nineG12OlderAdjacentTwoFarCut
end BB6.F321
