import F321MovingHighGate

set_option maxRecDepth 8192

namespace BB6.F321

/-- At d=96j+85 there are two guarded parents and three more
possible short paths. Both apparently live side routes die for
every j: FH violates odd-first congruence, and HHH violates
even-second divisibility. HHF is the sole remaining checkpoint.
The reverse implication checks the three exact forward guards. -/
theorem gateBranchJoin (j : Nat) :
    CounterReach (96*j+86) (96*j+85) ↔ CounterReach (42*j+36) (150*j+127) := by
  constructor
  · intro r
    rcases inverseAboveReset r (by omega) with ⟨_,hH⟩|⟨_,_,hF⟩
    · have hH' : CounterReach (144*j+129) (48*j+41) := by
        have E : (96*j+85-3)/2=48*j+41 := by omega
        rw [E] at hH
        have E' : 96*j+86+(48*j+41)+2=144*j+129 := by omega
        rwa [E'] at hH
      have hh := aboveResetOnlyHigh hH' (by omega) (by omega)
      have hh' : CounterReach (168*j+150) (24*j+19) := by
        have E : (48*j+41-3)/2=24*j+19 := by omega
        rw [E] at hh
        have E' : 144*j+129+(24*j+19)+2=168*j+150 := by omega
        rwa [E'] at hh
      rcases inverseAboveReset hh' (by omega) with ⟨_,hhh⟩|⟨_,_,hhf⟩
      · have hhh' : CounterReach (180*j+160) (12*j+8) := by
          have E : (24*j+19-3)/2=12*j+8 := by omega
          rw [E] at hhh
          have E' : 168*j+150+(12*j+8)+2=180*j+160 := by omega
          rwa [E'] at hhh
        have bad := counterEvenDRequiresFour hhh' (by omega) (by omega)
        omega
      · have E : (168*j+150-6)/4=42*j+36 := by omega
        rw [E] at hhf
        have E' : 24*j+19+3*(42*j+36)=150*j+127 := by omega
        rwa [E'] at hhf
    · have hF' : CounterReach (24*j+20) (168*j+145) := by
        have E : (96*j+86-6)/4=24*j+20 := by omega
        rw [E] at hF
        have E' : 96*j+85+3*(24*j+20)=168*j+145 := by omega
        rwa [E'] at hF
      have fh := aboveResetOnlyHigh hF' (by omega) (by omega)
      have fh' : CounterReach (108*j+93) (84*j+71) := by
        have E : (168*j+145-3)/2=84*j+71 := by omega
        rw [E] at fh
        have E' : 24*j+20+(84*j+71)+2=108*j+93 := by omega
        rwa [E'] at fh
      have bad := authenticOddFirstModFour fh' (by omega)
      omega
  · intro r
    have eF : step (42*j+36) (150*j+127)=some (168*j+150,24*j+19) := by
      unfold step
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
      congr 2 <;> omega
    have eH : step (168*j+150) (24*j+19)=some (144*j+129,48*j+41) := by
      unfold step
      rw [ite_eq_left (by omega)]
      congr 2 <;> omega
    have eHH : step (144*j+129) (48*j+41)=some (96*j+86,96*j+85) := by
      unfold step
      rw [ite_eq_left (by omega)]
      congr 2 <;> omega
    exact .next (.next (.next r eF) eH) eHH

/-- An entire subray has a unique even source after that join. -/
theorem gateBranchJoinEven (n : Nat) :
    CounterReach (192*n+86) (192*n+85) ↔ CounterReach (234*n+100) (150*n+62) := by
  have E := gateBranchJoin (2*n)
  have e1 : 96*(2*n)=192*n := by omega
  have e2 : 42*(2*n)=84*n := by omega
  have e3 : 150*(2*n)=300*n := by omega
  rw [e1,e2,e3] at E
  rw [E]
  constructor
  · intro r
    have h := aboveResetOnlyHigh r (by omega) (by omega)
    have h1 : (300*n+127-3)/2=150*n+62 := by omega
    rw [h1] at h
    have h2 : 84*n+36+(150*n+62)+2=234*n+100 := by omega
    rwa [h2] at h
  · intro r
    apply CounterReach.next r
    unfold step
    rw [ite_eq_left (by omega)]
    congr 2 <;> omega

/-- Even-before-moving: remove a whole ray with a primitive
divisibility contradiction beyond the branch join. -/
theorem gate85Ray (n : Nat) : ¬ CounterReach (384*n+86) (384*n+85) := by
  intro r
  have E := gateBranchJoinEven (2*n)
  have e : 192*(2*n)=384*n := by omega
  rw [e] at E
  have h := E.mp r
  have bad := counterEvenDRequiresFour h (by omega) (by omega)
  omega


/-- For the other parity, a second fork occurs at the surviving
checkpoint. On j=3 mod 4 both of its actual options are impossible. -/
theorem gate373Ray (n : Nat) : ¬ CounterReach (384*n+374) (384*n+373) := by
  intro r
  have E := gateBranchJoin (4*n+3)
  have e1 : 96*(4*n+3)+86=384*n+374 := by omega
  have e2 : 96*(4*n+3)+85=384*n+373 := by omega
  rw [e1,e2] at E
  have h := E.mp r
  have h' : CounterReach (168*n+162) (600*n+577) := by
    have e3 : 42*(4*n+3)+36=168*n+162 := by omega
    have e4 : 150*(4*n+3)+127=600*n+577 := by omega
    rwa [e3,e4] at h
  rcases inverseAboveReset h' (by omega) with ⟨_,hH⟩|⟨_,_,hF⟩
  · have E1 : (600*n+577-3)/2=300*n+287 := by omega
    rw [E1] at hH
    have H := authenticOddFirstModFour hH (by omega)
    omega
  · have E1 : (168*n+162-6)/4=42*n+39 := by omega
    rw [E1] at hF
    have H := counterEvenDRequiresFour hF (by omega) (by omega)
    omega


/-- The remaining odd arm really splits in two. No arithmetic
exclusion for either parent is asserted by this equivalence. -/
theorem gate181RayParents (n : Nat) :
    CounterReach (384*n+182) (384*n+181) ↔
      CounterReach (468*n+217) (300*n+137) ∨ CounterReach (42*n+18) (726*n+331) := by
  have E := gateBranchJoin (4*n+1)
  have e1 : 96*(4*n+1)+86=384*n+182 := by omega
  have e2 : 96*(4*n+1)+85=384*n+181 := by omega
  have e3 : 42*(4*n+1)+36=168*n+78 := by omega
  have e4 : 150*(4*n+1)+127=600*n+277 := by omega
  rw [e1,e2,e3,e4] at E
  rw [E]
  constructor
  · intro h
    rcases inverseAboveReset h (by omega) with ⟨_,hH⟩|⟨_,_,hF⟩
    · have h1 : (600*n+277-3)/2=300*n+137 := by omega
      rw [h1] at hH
      have h2 : 168*n+78+(300*n+137)+2=468*n+217 := by omega
      exact Or.inl (h2 ▸ hH)
    · have h1 : (168*n+78-6)/4=42*n+18 := by omega
      rw [h1] at hF
      have h2 : 600*n+277+3*(42*n+18)=726*n+331 := by omega
      exact Or.inr (h2 ▸ hF)
  · rintro (h|h)
    · apply CounterReach.next h
      unfold step
      rw [ite_eq_left (by omega)]
      congr 2 <;> omega
    · apply CounterReach.next h
      unfold step
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
      congr 2 <;> omega

#print axioms gate181RayParents

#print axioms gate373Ray

#print axioms gateBranchJoin
#print axioms gateBranchJoinEven
#print axioms gate85Ray

theorem gate2197Ray (j : Nat) : ¬ CounterReach (2197+6144*j+1) (2197+6144*j) := by
  intro r
  have e := gateBranchJoinEven (11+32*j)
  have a : 192*(11+32*j)+86=2197+6144*j+1 := by omega
  have b : 192*(11+32*j)+85=2197+6144*j := by omega
  rw [a,b] at e
  have p := e.mp r
  apply excludeEvenByMovingHigh (k:=1) (U:=669+1872*j) (C:=4385+12288*j) (E:=4*(929+2604*j))
    (by omega) (by omega) (by simp <;> omega) (by omega) (by omega) _ p
  exact movingHighTwoBad (k:=0) (q:=863+2421*j) (by omega) (by omega) (by omega) (by omega) (by simp; omega)

#print axioms gate2197Ray

theorem gate9493Ray (j : Nat) : ¬ CounterReach (9493+24576*j+1) (9493+24576*j) := by
  intro r
  have e := gateBranchJoinEven (49+128*j)
  have a : 192*(49+128*j)+86=9493+24576*j+1 := by omega
  have b : 192*(49+128*j)+85=9493+24576*j := by omega
  rw [a,b] at e
  have p := e.mp r
  apply excludeEvenByMovingHigh (k:=2) (U:=723+1872*j) (C:=18971+49152*j) (E:=8*(2281+5910*j))
    (by omega) (by omega) (by simp <;> omega) (by omega) (by omega) _ p
  exact movingHighThreeBad (by omega) (by omega) (by omega) (by omega)

#print axioms gate9493Ray

theorem gate29461Ray (j : Nat) : ¬ CounterReach (29461+98304*j+1) (29461+98304*j) := by
  intro r
  have e := gateBranchJoinEven (153+512*j)
  have a : 192*(153+512*j)+86=29461+98304*j+1 := by omega
  have b : 192*(153+512*j)+85=29461+98304*j := by omega
  rw [a,b] at e
  have p := e.mp r
  apply excludeEvenByMovingHigh (k:=3) (U:=561+1872*j) (C:=58901+196608*j) (E:=4*(14585+48684*j))
    (by omega) (by omega) (by simp <;> omega) (by omega) (by omega) _ p
  exact movingHighTwoBad (k:=0) (q:=11078+36981*j) (by omega) (by omega) (by omega) (by omega) (by simp; omega)

#print axioms gate29461Ray

theorem gate46357Ray (j : Nat) : ¬ CounterReach (46357+98304*j+1) (46357+98304*j) := by
  intro r
  have e := gateBranchJoinEven (241+512*j)
  have a : 192*(241+512*j)+86=46357+98304*j+1 := by omega
  have b : 192*(241+512*j)+85=46357+98304*j := by omega
  rw [a,b] at e
  have p := e.mp r
  apply excludeEvenByMovingHigh (k:=2) (U:=3531+7488*j) (C:=92699+196608*j) (E:=16*(5573+11820*j))
    (by omega) (by omega) (by simp <;> omega) (by omega) (by omega) _ p
  exact movingHighFourBad (k:=0) (q:=21780+46197*j) (by omega) (by omega) (by omega) (by omega) (by simp; omega)

#print axioms gate46357Ray


/-- Exact remaining even connector once the d=85 mod 384 ray
has been removed. -/
theorem gate277RaySource (n : Nat) :
    CounterReach (384*n+278) (384*n+277) ↔ CounterReach (468*n+334) (300*n+212) := by
  have E := gateBranchJoinEven (2*n+1)
  have e1 : 192*(2*n+1)+86=384*n+278 := by omega
  have e2 : 192*(2*n+1)+85=384*n+277 := by omega
  have e3 : 234*(2*n+1)+100=468*n+334 := by omega
  have e4 : 150*(2*n+1)+62=300*n+212 := by omega
  rwa [e1,e2,e3,e4] at E

/-- Two more large subrays fall to the retained tower's full
valuation and odd-source checks. -/
theorem gate1045Ray (j : Nat) : ¬ CounterReach (1536*j+1046) (1536*j+1045) := by
  intro r
  have E := gate277RaySource (4*j+2)
  have e1 : 384*(4*j+2)+278=1536*j+1046 := by omega
  have e2 : 384*(4*j+2)+277=1536*j+1045 := by omega
  rw [e1,e2] at E
  have p := E.mp r
  exact noAuthenticEvenSecondOddValuation (k:=1) (q:=79+117*j) (by omega)
    (by simp <;> omega) p

theorem gate1429Ray (j : Nat) : ¬ CounterReach (1536*j+1430) (1536*j+1429) := by
  intro r
  have E := gate277RaySource (4*j+3)
  have e1 : 384*(4*j+3)+278=1536*j+1430 := by omega
  have e2 : 384*(4*j+3)+277=1536*j+1429 := by omega
  rw [e1,e2] at E
  have p := E.mp r
  have bad := evenAboveResetOddSource (k:=1) (U:=435+468*j) p (by omega) (by omega)
    (by simp <;> omega) (by omega)
  omega

#print axioms gate277RaySource
#print axioms gate1045Ray
#print axioms gate1429Ray


/-- A compact necessary condition for the entire d=85 mod 96
family, not just for hand-picked examples. Of its sixteen
residues modulo 1536, at most six remain before moving-High cuts. -/
theorem gateBranchResidueCut {d : Nat} (hm : d%96=85)
    (r : CounterReach (d+1) d) :
    d%384=181 ∨ d%1536=277 ∨ d%1536=661 := by
  by_cases h : d%384=181
  · exact Or.inl h
  by_cases h1 : d%1536=277
  · exact Or.inr (Or.inl h1)
  by_cases h2 : d%1536=661
  · exact Or.inr (Or.inr h2)
  have D : d%384=85 ∨ d%384=373 ∨ d%1536=1045 ∨ d%1536=1429 := by omega
  rcases D with q | q | q | q
  · have t : d=384*(d/384)+85 := by omega
    exact False.elim (gate85Ray (d/384) (by rwa [←t,show 384*(d/384)+86=d+1 by omega]))
  · have t : d=384*(d/384)+373 := by omega
    exact False.elim (gate373Ray (d/384) (by rwa [←t,show 384*(d/384)+374=d+1 by omega]))
  · have t : d=1536*(d/1536)+1045 := by omega
    exact False.elim (gate1045Ray (d/1536) (by rwa [←t,show 1536*(d/1536)+1046=d+1 by omega]))
  · have t : d=1536*(d/1536)+1429 := by omega
    exact False.elim (gate1429Ray (d/1536) (by rwa [←t,show 1536*(d/1536)+1430=d+1 by omega]))

#print axioms gateBranchResidueCut

end BB6.F321
