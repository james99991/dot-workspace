import F321PhaseOneCut

namespace BB6.F321
set_option maxHeartbeats 1500000

/-- U is the odd part and j+1 the exact four-adic exponent of a+2.
For an earlier High source (U+z,z), the return to (a,2) consists of
that High, j Far moves, and either a final Far or a final Middle. -/
def PhaseTwoRoute (a j U z : Nat) : Prop :=
  U+2*z+1+6*(j+1)=a+2 ∨
    let x := 4^j*U-2
    2*x+2≤U+2*z+1+6*j ∧ U+2*z+1+6*j≤4*x

private theorem fourGrow (j U : Nat) (hU : 3≤U) :
    U+6*j≤4^j*U := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm]
    omega

/-- Exact forward reconstruction of a Far tower from both endpoints. -/
theorem farTowerReach (k : Nat) {b q a d : Nat} (hr : CounterReach b q)
    (hd : 1≤d) (ha : a+2=4^k*(b+2)) (hs : a+d=b+q+6*k) :
    CounterReach a d := by
  induction k generalizing a d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at ha
    have H : a=b ∧ d=q := by omega
    simpa only [H.1,H.2] using hr
  | succ k ih =>
    have H : a+2=4*(4^k*(b+2)) := ha.trans (by rw [Nat.pow_succ]; ac_rfl)
    let x := 4^k*(b+2)-2
    have p : 0<4^k := Nat.pow_pos (by decide)
    have p' : b+2≤4^k*(b+2) := by
      have E := Nat.mul_le_mul_right (b+2) (show 1≤4^k by omega)
      simpa using E
    have hx : x+2=4^k*(b+2) := by dsimp [x]; omega
    have xreach := ih (a:=x) (d:=d+3*x) (by omega) hx (by omega)
    have hstep : step x (d+3*x)=some (a,d) := by
      unfold step
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 2 <;> omega
    exact .next xreach hstep

private theorem phaseTwoParent {a : Nat} (hr : CounterReach a 2) :
    ∃ x y, CounterReach x y ∧ a=4*x+6 ∧ x%2=y%2 ∧
      (y=2+3*x ∨ (x+2≤y ∧ y≤3*x)) := by
  cases hr with
  | @next x y b e hp hh =>
    unfold step at hh
    split at hh
    · simp only [Option.some.injEq,Prod.mk.injEq] at hh
      omega
    · split at hh
      · contradiction
      · split at hh
        · simp only [Option.some.injEq,Prod.mk.injEq] at hh
          omega
        · split at hh
          · simp only [Option.some.injEq,Prod.mk.injEq] at hh
            exact ⟨x,y,hp,by omega,by omega,Or.inl (by omega)⟩
          · split at hh <;> simp only [Option.some.injEq,Prod.mk.injEq] at hh
            · exact ⟨x,y,hp,by omega,by omega,Or.inr (by omega)⟩
            · omega

private theorem oddSourceHighParent {b d : Nat} (hr : CounterReach b d)
    (hb : b%2=1) (hg : 2<d) :
    ∃ z, d=2*z+3 ∧ z%6=1 ∧ CounterReach (b+z+2) z := by
  rcases inverseAboveReset hr hg with ⟨hd,hH⟩ | ⟨hd,_,_⟩
  · have H := authenticCounterPolarity hr
    unfold CounterPolarity at H
    have hm := authenticOddFirstModFour hr hb
    exact ⟨(d-3)/2,by omega,by omega,hH⟩
  · omega

private theorem phaseTwoRouteNecessary (j : Nat) {a U : Nat}
    (hr : CounterReach a 2) (hA : a+2=4^(j+1)*U)
    (hU : 3≤U) (ho : U%2=1) :
    ∃ z, z%6=1 ∧ CounterReach (U+z) z ∧ PhaseTwoRoute a j U z := by
  obtain ⟨x,y,hxy,ha,hpar,hcase⟩ := phaseTwoParent hr
  have ht : x+2=4^j*U := by
    have H : a+2=4*(4^j*U) := hA.trans (by rw [Nat.pow_succ]; ac_rfl)
    omega
  have hG := fourGrow j U hU
  have hy : 2<y := by rcases hcase with h|h <;> omega
  have ancestry : ∃ b d, CounterReach b d ∧ b+2=U ∧ b+d+6*j=x+y := by
    cases j with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at ht
      exact ⟨x,y,hxy,ht,by omega⟩
    | succ k =>
      have H : x+2=4*(4^k*U) := ht.trans (by rw [Nat.pow_succ]; ac_rfl)
      exact peelFarTower (k+1) hxy hy (by omega) ht
  obtain ⟨b,d,hbd,hbu,hs⟩ := ancestry
  have H := hG
  rw [← ht] at H
  obtain ⟨z,hz,hzm,hreach⟩ := oddSourceHighParent hbd (by omega) (by omega)
  have he : b+z+2=U+z := by omega
  rw [he] at hreach
  refine ⟨z,hzm,hreach,?_⟩
  unfold PhaseTwoRoute
  have hx : 4^j*U-2=x := by omega
  rw [hx]
  rcases hcase with h|h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem phaseTwoRouteSufficient (j : Nat) {a U z : Nat}
    (hA : a+2=4^(j+1)*U) (hU : 3≤U)
    (ho : U%2=1) (hr : CounterReach (U+z) z) (route : PhaseTwoRoute a j U z) :
    CounterReach a 2 := by
  have hH : step (U+z) z=some (U-2,2*z+3) := by
    unfold step
    rw [ite_eq_left (by omega)]
    congr 2
    omega
  have hfirst := CounterReach.next hr hH
  have hbase : U-2+2=U := by omega
  unfold PhaseTwoRoute at route
  rcases route with hFar|hMid
  · exact farTowerReach (j+1) hfirst (by decide) (by rw [hbase]; exact hA) (by omega)
  · let x := 4^j*U-2
    let S := U+2*z+1+6*j
    let y := S-x
    change 2*x+2≤S ∧ S≤4*x at hMid
    have G := fourGrow j U hU
    have ex : x+2=4^j*U := by dsimp [x]; omega
    have xy : x+2≤y ∧ y≤3*x := by dsimp [y]; omega
    have hpit : (y-x)%2=0 := by dsimp [y,S]; omega
    have hrMid : CounterReach x y :=
      farTowerReach j hfirst (by omega) (by rw [hbase]; exact ex) (by dsimp [y,S]; omega)
    have hm : a=4*x+6 := by
      have H : a+2=4*(4^j*U) := hA.trans (by rw [Nat.pow_succ]; ac_rfl)
      omega
    have hstep : step x y=some (a,2) := by
      unfold step
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),ite_eq_left hpit,hm]
    exact .next hrMid hstep

theorem phaseTwoConnectorIff (j : Nat) {a U : Nat}
    (hA : a+2=4^(j+1)*U) (hU : 3≤U) (ho : U%2=1) :
    CounterReach a 2 ↔
      ∃ z, z%6=1 ∧ CounterReach (U+z) z ∧ PhaseTwoRoute a j U z := by
  constructor
  · intro hr
    exact phaseTwoRouteNecessary j hr hA hU ho
  · rintro ⟨z,_,hr,hpath⟩
    exact phaseTwoRouteSufficient j hA hU ho hr hpath

/-- No all-Far connector is possible in this case, so every authentic
predecessor must be in the explicit bounded Middle interval. -/
theorem phaseTwoFarBlocked (j : Nat) {a U : Nat}
    (hA : a+2=4^(j+1)*U) (hU : 3≤U) (ho : U%2=1)
    (bad : (U+2*(j+1))%4≠1) :
    CounterReach a 2 ↔
      ∃ z, z%6=1 ∧ CounterReach (U+z) z ∧
        let x := 4^j*U-2
        2*x+2≤U+2*z+1+6*j ∧ U+2*z+1+6*j≤4*x := by
  rw [phaseTwoConnectorIff j hA hU ho]
  have H : a+2=4*(4^j*U) := hA.trans (by rw [Nat.pow_succ]; ac_rfl)
  constructor
  · rintro ⟨z,hz,hr,hFar|hMid⟩
    · omega
    · exact ⟨z,hz,hr,hMid⟩
  · rintro ⟨z,hz,hr,hMid⟩
    exact ⟨z,hz,hr,Or.inr hMid⟩

/-- Refine the Middle progression by the immediate predecessors
of the earlier High source. This removes half its residues when U is
one modulo eight. -/
theorem typeOneLineModEight {U z : Nat} (hr : CounterReach (U+z) z)
    (hu : U%8=1) (hz : z%6=1) (hg : 2<z) : z%8=3 ∨ z%8=5 := by
  rcases inverseAboveReset hr hg with ⟨_,hH⟩ | ⟨hF,ha,hpre⟩
  · let d := (z-3)/2
    have H : z=2*d+3 := by dsimp [d]; omega
    change CounterReach (U+z+d+2) d at hH
    by_cases h : d%2=0
    · obtain ⟨k,q,_,ht⟩ := authenticEvenSecondValuation hH h
      have hv : U+z+d+2+2=4*(4^k*(2*q+1)) :=
        ht.trans (by rw [Nat.pow_succ]; ac_rfl)
      omega
    · have h := authenticOddFirstModFour hH (by omega)
      omega
  · let x := (U+z-6)/4
    have H : U+z=4*x+6 := by dsimp [x]; omega
    change CounterReach x (z+3*x) at hpre
    have hp := authenticCounterPolarity hpre
    unfold CounterPolarity at hp
    omega

#print axioms farTowerReach
#print axioms phaseTwoConnectorIff
#print axioms phaseTwoFarBlocked
#print axioms typeOneLineModEight
end BB6.F321
