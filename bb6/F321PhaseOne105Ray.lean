import F321PhaseOneCut

namespace BB6.F321
set_option maxHeartbeats 1000000

private theorem fixedHighAncestor {a d p q : Nat}
    (h : CounterReach (a+(d-3)/2+2) ((d-3)/2))
    (hd : d=2*q+3) (ha : p=a+q+2) : CounterReach p q := by
  have H : (d-3)/2=q := by omega
  rwa [H,← ha] at h

private theorem fixedFarAncestor {a d p q : Nat}
    (h : CounterReach ((a-6)/4) (d+3*((a-6)/4)))
    (ha : a=4*p+6) (hd : q=d+3*p) : CounterReach p q := by
  have H : (a-6)/4=p := by omega
  rwa [H,← hd] at h

/-- An entire phase-one residue ray, found by the exact backward search.
The proof traverses every admissible predecessor and ends in checked
violations of the existing even/odd source invariants. -/
theorem phaseOne105ResidueRayNoRoot (t : Nat) :
    ¬ CounterReach (44696+32768*t) 1 := by
  intro hr
  obtain ⟨p,hp,H⟩ := equalOnlyAncestor hr (by omega)
  have he : p=22346+16384*t := by omega
  rw [he] at hp
  rcases inverseAboveReset hp (by omega) with ⟨odd1,H1⟩ | ⟨div1,min1,F1⟩
  · omega
  · have vF1 : CounterReach (5585+4096*t) (39101+28672*t) :=
      fixedFarAncestor F1 (by omega) (by omega)
    rcases inverseAboveReset vF1 (by omega) with ⟨odd2,H2⟩ | ⟨div2,min2,F2⟩
    · have vH2 : CounterReach (25136+18432*t) (19549+14336*t) :=
        fixedHighAncestor H2 (by omega) (by omega)
      rcases inverseAboveReset vH2 (by omega) with ⟨odd3,H3⟩ | ⟨div3,min3,F3⟩
      · have vH3 : CounterReach (34911+25600*t) (9773+7168*t) :=
          fixedHighAncestor H3 (by omega) (by omega)
        rcases inverseAboveReset vH3 (by omega) with ⟨odd4,H4⟩ | ⟨div4,min4,F4⟩
        · have vH4 : CounterReach (39798+29184*t) (4885+3584*t) :=
            fixedHighAncestor H4 (by omega) (by omega)
          rcases inverseAboveReset vH4 (by omega) with ⟨odd5,H5⟩ | ⟨div5,min5,F5⟩
          · have vH5 : CounterReach (42241+30976*t) (2441+1792*t) :=
              fixedHighAncestor H5 (by omega) (by omega)
            rcases inverseAboveReset vH5 (by omega) with ⟨odd6,H6⟩ | ⟨div6,min6,F6⟩
            · have vH6 : CounterReach (43462+31872*t) (1219+896*t) :=
                fixedHighAncestor H6 (by omega) (by omega)
              rcases inverseAboveReset vH6 (by omega) with ⟨odd7,H7⟩ | ⟨div7,min7,F7⟩
              · have vH7 : CounterReach (44072+32320*t) (608+448*t) :=
                  fixedHighAncestor H7 (by omega) (by omega)
                have E := counterEvenDRequiresFour vH7 (by omega) (by omega)
                omega
              · have vF7 : CounterReach (10864+7968*t) (33811+24800*t) :=
                  fixedFarAncestor F7 (by omega) (by omega)
                rcases inverseAboveReset vF7 (by omega) with ⟨odd9,H9⟩ | ⟨div9,min9,F9⟩
                · have vH9 : CounterReach (27770+20368*t) (16904+12400*t) :=
                    fixedHighAncestor H9 (by omega) (by omega)
                  have E := evenAboveResetOddSource vH9 (by omega) (by omega)
                    (k:=1) (U:=6943+5092*t) (by simp; omega) (by omega)
                  omega
                · omega
            · omega
          · have vF5 : CounterReach (9948+7296*t) (34729+25472*t) :=
              fixedFarAncestor F5 (by omega) (by omega)
            rcases inverseAboveReset vF5 (by omega) with ⟨odd11,H11⟩ | ⟨div11,min11,F11⟩
            · have vH11 : CounterReach (27313+20032*t) (17363+12736*t) :=
                fixedHighAncestor H11 (by omega) (by omega)
              have E := authenticOddFirstModFour vH11 (by omega)
              omega
            · omega
        · omega
      · omega
    · omega

theorem phaseOne11928Mod32768NoRoot {a : Nat} (hm : a%32768=11928) :
    ¬ CounterReach a 1 := by
  intro hr
  by_cases h : a<44696
  · have hh : a=11928 := by omega
    subst a
    have H := phaseOneAuthenticResidues hr
    omega
  · have hh : a=44696+32768*(a/32768-1) := by omega
    rw [hh] at hr
    exact phaseOne105ResidueRayNoRoot _ hr

/-- An infinite surviving-looking subprogression of the previously
identified H^(21+42j) F H^3 halts is excluded by the predecessor tree. -/
theorem oneFarThreeHighTreeCut {a U h j : Nat}
    (hj : h=21+42*j) (hU : 49*U=60*2^h+87)
    (ha : a+h+6=U+4*2^h) (hj2 : j%16384=2) :
    ¬ CounterReach a 1 := by
  have hh : h%32768=105 := by
    clear hU ha
    omega
  have hbig : 15≤h := by omega
  have H : 32768 ∣ 2^h := by
    refine ⟨2^(h-15),?_⟩
    have eq : h=h-15+15 := by omega
    calc
      2^h = 2^(h-15+15) := congrArg (fun t : Nat => (2:Nat)^t) eq
      _ = 32768*2^(h-15) := by rw [Nat.pow_add, show (2:Nat)^15=32768 from rfl, Nat.mul_comm]
  obtain ⟨m,hm⟩ := H
  have Ures : U%32768=12039 := by
    clear hj ha hj2 hh hbig
    have H : U+32768*(34*U)=12039+32768*(1364220*m+60) := by omega
    clear hU hm
    omega
  have ares : a%32768=11928 := by
    clear hU hj hj2 hbig
    omega
  exact phaseOne11928Mod32768NoRoot ares

theorem phaseOne105ReallyStops :
    run 109 (211930484021829699123693727723160,1) =
      some (105965242010914849561846863861638,105965242010914849561846863861637) := by
  decide

#print axioms phaseOne105ResidueRayNoRoot
#print axioms phaseOne105ReallyStops
#print axioms phaseOne11928Mod32768NoRoot
#print axioms oneFarThreeHighTreeCut
end BB6.F321

