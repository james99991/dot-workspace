import F321OddSourceTower

namespace BB6.F321

/-- Shift the physical coordinates by (2,3). One inverse High
halves D, decreases the shifted sum C by one, and is forced
unless the shifted first coordinate is divisible by four. -/
theorem shiftedForcedHigh {C E : Nat}
    (h : CounterReach (C-2*E-2) (2*E-3))
    (hC : 2*E+2≤C) (hE : 3≤E) (h4 : (C-2*E)%4≠0) :
    CounterReach (C-E-3) (E-3) := by
  rcases inverseAboveReset h (by omega) with ⟨_,r⟩|⟨bad,_,_⟩
  · have u : (2*E-3-3)/2=E-3 := by omega
    rw [u] at r
    have v : C-2*E-2+(E-3)+2=C-E-3 := by omega
    rwa [v] at r
  · omega

/-- Preserve the exact shifted sum through all k forced Far inverses. -/
theorem shiftedOddSource {a d k U C E : Nat}
    (hr : CounterReach a d) (hd : d%2=0) (hg : 2<d)
    (hu : a+2=4^k*U) (hC : C+6*k=a+d+5) (hE : U+E=C) :
    CounterReach (C-E-2) (E-3) ∧ 2≤U := by
  obtain ⟨b,e,hb,hbU,hSum⟩ := peelFarTower k hr hg hd hu
  have B : C-E-2=b := by omega
  have D : E-3=e := by omega
  simpa only [B,D] using And.intro hb (show 2≤U by omega)

/-- c=1, e=2: after two forced inverse High moves, the
last physical second counter is even. The moving odd valuation of the
last shifted first coordinate is impossible. -/
theorem movingHighTwoBad {C Y k q : Nat}
    (hC : 4*Y+2≤C) (hY : 6≤Y) (ho : Y%2=1) (hc : C%4=1)
    (bad : C-2-Y=2*(4^k*(2*q+1))) :
    ¬ CounterReach (C-4*Y-2) (4*Y-3) := by
  intro hr
  have h1 := shiftedForcedHigh (C:=C) (E:=2*Y)
    (by simpa only [show 2*(2*Y)=4*Y by omega] using hr) (by omega) (by omega) (by omega)
  have h1' : CounterReach (C-1-2*Y-2) (2*Y-3) := by
    simpa only [show C-1-2*Y-2=C-2*Y-3 by omega] using h1
  have h2 := shiftedForcedHigh (C:=C-1) (E:=Y) h1' (by omega) (by omega) (by omega)
  exact noAuthenticEvenSecondOddValuation (k:=k) (q:=q) (by omega) (by omega) h2

/-- c=3, e=3: the second inverse lands at an odd first coordinate
with D≡2 (mod 4), contrary to the checked odd-source rule. -/
theorem movingHighThreeBad {C Y : Nat}
    (hC : 8*Y+2≤C) (hY : 6≤Y) (ho : Y%2=1) (hc : C%4=3) :
    ¬ CounterReach (C-8*Y-2) (8*Y-3) := by
  intro hr
  have h1 := shiftedForcedHigh (C:=C) (E:=4*Y)
    (by simpa only [show 2*(4*Y)=8*Y by omega] using hr) (by omega) (by omega) (by omega)
  have h1' : CounterReach (C-1-2*(2*Y)-2) (2*(2*Y)-3) := by
    simpa only [show 2*(2*Y)=4*Y by omega,show C-1-4*Y-2=C-4*Y-3 by omega] using h1
  have h2 := shiftedForcedHigh (C:=C-1) (E:=2*Y) h1' (by omega) (by omega) (by omega)
  have v := authenticOddFirstModFour h2 (by omega)
  omega

/-- c=3, e=4: the intervening shifted first residues are 2,1,2.
The fourth inverse again ends at an even physical second counter. -/
theorem movingHighFourBad {C Y k q : Nat}
    (hC : 16*Y+2≤C) (hY : 6≤Y) (ho : Y%2=1) (hc : C%4=3)
    (bad : C-4-Y=2*(4^k*(2*q+1))) :
    ¬ CounterReach (C-16*Y-2) (16*Y-3) := by
  intro hr
  have h1 := shiftedForcedHigh (C:=C) (E:=8*Y)
    (by simpa only [show 2*(8*Y)=16*Y by omega] using hr) (by omega) (by omega) (by omega)
  have h1' : CounterReach (C-1-2*(4*Y)-2) (2*(4*Y)-3) := by
    simpa only [show 2*(4*Y)=8*Y by omega,show C-1-8*Y-2=C-8*Y-3 by omega] using h1
  have h2 := shiftedForcedHigh (C:=C-1) (E:=4*Y) h1' (by omega) (by omega) (by omega)
  have h2' : CounterReach (C-2-2*(2*Y)-2) (2*(2*Y)-3) := by
    simpa only [show 2*(2*Y)=4*Y by omega,show C-2-4*Y-2=C-1-4*Y-3 by omega] using h2
  have h3 := shiftedForcedHigh (C:=C-2) (E:=2*Y) h2' (by omega) (by omega) (by omega)
  have h3' : CounterReach (C-3-2*Y-2) (2*Y-3) := by
    simpa only [show C-3-2*Y-2=C-2-2*Y-3 by omega] using h3
  have h4 := shiftedForcedHigh (C:=C-3) (E:=Y) h3' (by omega) (by omega) (by omega)
  exact noAuthenticEvenSecondOddValuation (k:=k) (q:=q) (by omega) (by omega) h4


/-- A certified exclusion on the forced odd source excludes the original
even coordinate. This can be used before enumerating inverse branches. -/
theorem excludeEvenByMovingHigh {a d k U C E : Nat}
    (hd : d%2=0) (hg : 2<d)
    (hu : a+2=4^k*U) (hC : C+6*k=a+d+5) (hE : U+E=C)
    (safe : ¬ CounterReach (C-E-2) (E-3)) : ¬ CounterReach a d := by
  intro h
  exact safe (shiftedOddSource h hd hg hu hC hE).1

theorem gate211Ray (j : Nat) : ¬ CounterReach (211+6144*j+1) (211+6144*j) := by
  intro h
  have p := gateEvenHighParent (e:=104+3072*j) h (by omega) (by omega)
  apply excludeEvenByMovingHigh (k:=3) (U:=5+144*j) (C:=409+12288*j) (E:=4*(101+3036*j))
    (by omega) (by omega) (by simp <;> omega) (by omega) (by omega) _ p
  exact movingHighTwoBad (k:=0) (q:=76+2313*j) (by omega) (by omega) (by omega) (by omega) (by simp; omega)

theorem gate1267Ray (j : Nat) : ¬ CounterReach (1267+1536*j+1) (1267+1536*j) := by
  intro h
  have p := gateEvenHighParent (e:=632+768*j) h (by omega) (by omega)
  apply excludeEvenByMovingHigh (k:=2) (U:=119+144*j) (C:=2527+3072*j) (E:=8*(301+366*j))
    (by omega) (by omega) (by simp <;> omega) (by omega) (by omega) _ p
  exact movingHighThreeBad (by omega) (by omega) (by omega) (by omega)

theorem gate3571Ray (j : Nat) : ¬ CounterReach (3571+6144*j+1) (3571+6144*j) := by
  intro h
  have p := gateEvenHighParent (e:=1784+3072*j) h (by omega) (by omega)
  apply excludeEvenByMovingHigh (k:=2) (U:=335+576*j) (C:=7135+12288*j) (E:=16*(425+732*j))
    (by omega) (by omega) (by simp <;> omega) (by omega) (by omega) _ p
  exact movingHighFourBad (k:=0) (q:=1676+2889*j) (by omega) (by omega) (by omega) (by omega) (by simp; omega)


/-- For exact backwards search: every authentic configuration above
the reset boundary has one of the two reconstructed parents, and
the reconstructed forward guard really was taken. -/
theorem inverseAboveResetWithGuard {a d : Nat} (h : CounterReach a d) (hg : 2<d) :
    (d%2=1 ∧ CounterReach (a+(d-3)/2+2) ((d-3)/2) ∧
      step (a+(d-3)/2+2) ((d-3)/2)=some (a,d)) ∨
    ((a+2)%4=0 ∧ 6≤a ∧ CounterReach ((a-6)/4) (d+3*((a-6)/4)) ∧
      step ((a-6)/4) (d+3*((a-6)/4))=some (a,d)) := by
  cases h with
  | root => omega
  | @next x y b e hr hs =>
    have H := hs
    unfold step at H
    split at H
    · simp only [Option.some.injEq,Prod.mk.injEq] at H
      have hy : (d-3)/2=y := by omega
      have hx : a+(d-3)/2+2=x := by omega
      exact Or.inl ⟨by omega,by rw [hx,hy]; exact hr,by rw [hx,hy]; exact hs⟩
    · split at H
      · contradiction
      · split at H
        · simp only [Option.some.injEq,Prod.mk.injEq] at H; omega
        · split at H
          · simp only [Option.some.injEq,Prod.mk.injEq] at H
            have hx : (a-6)/4=x := by omega
            have hy : d+3*((a-6)/4)=y := by omega
            exact Or.inr ⟨by omega,by omega,by rw [hy,hx]; exact hr,by rw [hy,hx]; exact hs⟩
          · split at H <;> simp only [Option.some.injEq,Prod.mk.injEq] at H <;> omega

/-- A bad result on both guarded parents propagates towards the
requested tape. Absent guards count as impossible branches. -/
theorem closeAboveReset {a d : Nat} (hg : 2<d)
    (hH : d%2=1 → step (a+(d-3)/2+2) ((d-3)/2)=some (a,d) →
      ¬ CounterReach (a+(d-3)/2+2) ((d-3)/2))
    (hF : (a+2)%4=0 → 6≤a → step ((a-6)/4) (d+3*((a-6)/4))=some (a,d) →
      ¬ CounterReach ((a-6)/4) (d+3*((a-6)/4))) :
    ¬ CounterReach a d := by
  intro h
  rcases inverseAboveResetWithGuard h hg with ⟨p,r,g⟩ | ⟨p,l,r,g⟩
  · exact hH p g r
  · exact hF p l g r

#print axioms inverseAboveResetWithGuard
#print axioms closeAboveReset


theorem aboveResetOnlyHigh {a d : Nat} (h : CounterReach a d) (hg : 2<d)
    (h4 : (a+2)%4≠0) : CounterReach (a+(d-3)/2+2) ((d-3)/2) := by
  rcases inverseAboveReset h hg with ⟨_,r⟩|⟨bad,_,_⟩
  · exact r
  · contradiction

theorem aboveResetOnlyFar {a d : Nat} (h : CounterReach a d) (hg : 2<d)
    (hp : d%2=0) : CounterReach ((a-6)/4) (d+3*((a-6)/4)) := by
  rcases inverseAboveReset h hg with ⟨bad,_⟩|⟨_,_,r⟩
  · omega
  · exact r

/-- This ray survives the immediate moving gate. Pull back H F H H
before applying the two-High obstruction at the next even source. -/
theorem gate1771Ray (j : Nat) : ¬ CounterReach (1771+24576*j+1) (1771+24576*j) := by
  intro h
  have p := gateEvenHighParent (e:=884+12288*j) h (by omega) (by omega)
  have f := aboveResetOnlyFar p (by omega) (by omega)
  have f' : CounterReach (663+9216*j) (2873+39936*j) := by
    have e : (3*(884+12288*j)+6-6)/4=663+9216*j := by omega
    rw [e] at f
    have s : 884+12288*j+3*(663+9216*j)=2873+39936*j := by omega
    rwa [s] at f
  have g := aboveResetOnlyHigh f' (by omega) (by omega)
  have g' : CounterReach (2100+29184*j) (1435+19968*j) := by
    have d : (2873+39936*j-3)/2=1435+19968*j := by omega
    rw [d] at g
    have a : 663+9216*j+(1435+19968*j)+2=2100+29184*j := by omega
    rwa [a] at g
  have b := aboveResetOnlyHigh g' (by omega) (by omega)
  have b' : CounterReach (2818+39168*j) (716+9984*j) := by
    have d : (1435+19968*j-3)/2=716+9984*j := by omega
    rw [d] at b
    have a : 2100+29184*j+(716+9984*j)+2=2818+39168*j := by omega
    rwa [a] at b
  apply excludeEvenByMovingHigh (k:=1) (U:=705+9792*j) (C:=3533+49152*j) (E:=4*(707+9840*j))
    (by omega) (by omega) (by simp <;> omega) (by omega) (by omega) _ b'
  exact movingHighTwoBad (k:=1) (q:=176+2457*j) (by omega) (by omega) (by omega) (by omega) (by simp; omega)

#print axioms gate1771Ray

#print axioms gate211Ray
#print axioms gate1267Ray
#print axioms gate3571Ray

#print axioms movingHighTwoBad
#print axioms movingHighThreeBad
#print axioms movingHighFourBad
end BB6.F321
