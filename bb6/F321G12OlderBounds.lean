import F321G12DeterminantWindow

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace BB6.F321

private theorem olderX8 {X Z g : Nat} (prod : X=2^g*Z) (h : 3≤g) :
    X%8=0 := by
  obtain ⟨t,ht⟩ := scaleDvd (h:=g) (m:=3) h
  change 2^g=8*t at ht
  rw [prod,ht,Nat.mul_assoc,Nat.mul_mod_right]

private theorem middleSecondMod3 {a d : Nat} (a6 : a%6=0)
    (odd : (d-a)%2=1) (le : a<d) (pol : (a=1 ∧ d=1) ∨ CounterPolarity a d) :
    (d+3)%3=1 := by
  unfold CounterPolarity at pol
  omega

private theorem middleSecondLt {h g Z v y W : Nat} (zp : 4≤Z)
    (prod : y+3=2^g*Z) (yd : y≤3*v)
    (mass : 12*v+W+3*h+27=8*2^h) :
    g<h := by
  by_cases q : h≤g
  · have U : y+3<2*2^h := by omega
    have X := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) q)
    have Y := Nat.mul_le_mul_left (2^h) zp
    rw [←prod] at X
    omega
  · omega

private theorem middlePhaseOneInput8 {h i b g v y : Nat}
    (dep : i+2=h) (h8 : h%8=4) (v8 : v%8=6)
    (Y : (y+3)%8=0) (mass : b+1+i+g+11=v+2+(y+3)) :
    (b+g)%8=2 := by omega

/-- In a genuine older one-Far route, either its first High
depth is h-2 and the last High block is strictly shorter than
(h+36)/3, or its first High depth is h-1 and only two short
last High lengths remain. -/
theorem nineG12OlderMixedRouteBounds {h j p v y U W c i g Z b : Nat}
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
    (i+2=h ∧ 3*g<h+36) ∨ (i+1=h ∧ c=1 ∧ (g=3 ∨ g=11)) := by
  have P := nineG12OlderOneFarTailCut hh hu pFrom mid e older hc zp prod hf bmass previous even
  rcases P with low|high
  · have R := nineG12PhaseOneMod24 hh hu pFrom e
    have V6 : v%6=0 := by
      have m := mid.1
      clear hu e pFrom hf prod hh mid bmass low hc
      omega
    have yPhase := middleSecondMod3 V6 mid.2.2.2 mid.2.1 (authenticCounterPolarity older)
    have M := nineG12MiddleMass pFrom mid.1 e
    have par := olderPhaseParity hc yPhase prod hf
    have gh := middleSecondLt zp prod mid.2.2.1 M
    refine Or.inl ⟨low,?_⟩
    rcases hc with rfl|rfl
    · by_cases small : g<3
      · clear hu e pFrom hf prod hh mid bmass low zp par gh yPhase M R V6
        omega
      · have X8 := olderX8 prod (Nat.le_of_not_gt small)
        have ures := nineUres hh hu
        have V8 : v%8=6 := by
          have m := mid.1
          clear hu e hf prod bmass mid low R V6 M
          omega
        have H8 : h%8=4 := by
          clear hu e hf prod bmass pFrom
          omega
        have b8 := middlePhaseOneInput8 low H8 V8 X8 bmass
        exact nineG12OlderLowOneThirdBound hh gh b8 previous
          (nineG12OlderLowOneLedger hu e M low prod (by simpa [← Nat.mul_assoc] using hf))
    · have go : g%2=1 := by
        simp only [show (2:Nat)≠1 by decide,ite_false] at par
        have h2 : h%2=0 := by
          clear hu e hf prod bmass pFrom
          omega
        clear hu e pFrom hf prod bmass hh mid M R V6 zp gh yPhase
        omega
      exact nineG12OlderLowTwoThirdBound hh go gh (nineG12OlderLowTwoLedger hu e M low prod (by simpa [← Nat.mul_assoc] using hf))
  · exact Or.inr high

#print axioms nineG12OlderMixedRouteBounds
end BB6.F321
