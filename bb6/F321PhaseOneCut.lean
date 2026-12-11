import F321OddSourceTower

namespace BB6.F321
set_option maxHeartbeats 1500000

private theorem typeDifferentParity {a d : Nat} (hr : CounterReach a d)
    (h : a%2≠d%2) : a%2=0 ∧ d%6=1 := by
  have H := authenticCounterPolarity hr
  unfold CounterPolarity at H
  omega

private theorem equalPhaseOneShape {n : Nat} (hr : CounterReach n n) :
    (2*n+4)%8=6 ∨ (2*n+4)%24=8 := by
  rcases authenticCounterPolarity hr with ⟨h,_⟩ | h
  · omega
  · unfold CounterPolarity at h
    have h3 : n%3=2 := by omega
    by_cases he : n%2=0
    · obtain ⟨k,q,_,ht⟩ := authenticEvenSecondValuation hr he
      have H : n+2=4*(4^k*(2*q+1)) :=
        ht.trans (by rw [Nat.pow_succ]; ac_rfl)
      omega
    · have h4 := authenticOddFirstModFour hr (by omega)
      omega

/-- All authentic first-coordinate values at phase one lie in a small
residue union, with the original seed handled explicitly. -/
theorem phaseOneAuthenticResidues {a : Nat} (hr : CounterReach a 1) :
    a=1 ∨ a%8=6 ∨ a%24=8 := by
  cases hr with
  | root => exact Or.inl rfl
  | @next x y b e hp hh =>
    unfold step at hh
    split at hh
    · simp only [Option.some.injEq,Prod.mk.injEq] at hh
      omega
    · split at hh
      · contradiction
      · split at hh
        · rename_i hxy
          subst y
          simp only [Option.some.injEq,Prod.mk.injEq] at hh
          have H := equalPhaseOneShape hp
          rw [hh.1] at H
          exact Or.inr H
        · split at hh
          · simp only [Option.some.injEq,Prod.mk.injEq] at hh
            have H := typeDifferentParity hp (by omega)
            omega
          · split at hh <;> simp only [Option.some.injEq,Prod.mk.injEq] at hh
            · omega
            · have H := typeDifferentParity hp (by omega)
              omega

private theorem powTwoEvenMod3 (t : Nat) : 2^(2*t)%3=1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem phaseOnePureHighIndexCut {a h x y : Nat}
    (hr : CounterReach a 1) (guards : ∀ j<h, highBlockGood a 1 j)
    (ht : run h (a,1)=some (x,y)) (hg : x=y+1) :
    h%8=4 ∨ h%24=18 := by
  obtain ⟨floor,sim⟩ := highGuardBlock h a 1 guards
  rw [ht] at sim
  simp only [Option.some.injEq,Prod.mk.injEq] at sim
  have z : 4≤4*2^h := by
    have H : 0<2^h := Nat.pow_pos (by decide)
    omega
  have eq : a+6+h=8*2^h := by omega
  rcases phaseOneAuthenticResidues hr with hroot | hsix | htwelve
  · have H (j : Nat) : j+7<8*2^j := by
      induction j with
      | zero => decide
      | succ j ih => rw [Nat.pow_succ]; omega
    have hh := H h
    omega
  · exact Or.inl (by omega)
  · have hEven : h=2*(h/2) := by omega
    have pp := powTwoEvenMod3 (h/2)
    have h3 : 2^h%3=1 := by rwa [← hEven] at pp
    exact Or.inr (by omega)

/-- First two parameter classes of the earlier prepared
H^(21+42*j) F H^3 family cannot come from an authentic reset. -/
theorem oneFarThreeHighEvenHalfCut {a U h j : Nat}
    (hj : h=21+42*j) (hU : 49*U=60*2^h+87)
    (ha : a+h+6=U+4*2^h) (hsmall : j%4≤1) :
    ¬ CounterReach a 1 := by
  intro hr
  have hp : h≥3 := by omega
  have h2 : ∃ t:Nat, h=2*t+1 := ⟨h/2, by omega⟩
  obtain ⟨t,htt⟩ := h2
  have h3 : 2^h%3=2 := by
    rw [htt,Nat.pow_succ,Nat.mul_mod,powTwoEvenMod3]
  have H8 : 8 ∣ 2^h := by
    refine ⟨2^(h-3),?_⟩
    have H : h=h-3+3 := by omega
    calc
      2^h = 2^(h-3+3) := congrArg (fun t : Nat => (2:Nat)^t) H
      _ = 8*2^(h-3) := by rw [Nat.pow_add, show (2:Nat)^3=8 from rfl, Nat.mul_comm]
  obtain ⟨w,hw⟩ := H8
  have hpow : 2^h%24=8 := by
    clear hr hj hU ha hsmall hp t htt
    omega
  have hud : U%24=15 := by
    clear hr hj ha h3 hsmall hp t htt w hw
    omega
  have hab : (a+h+6)%24=23 := by
    clear hr hj hU h3 hsmall hp t htt w hw
    omega
  have hor := phaseOneAuthenticResidues hr
  clear hU hw hpow hud h3 ha htt
  have hrange : j%4=0 ∨ j%4=1 := by omega
  rcases hrange with hz|hz
  · have hh : h%24=21 := by omega
    omega
  · have hh : h%24=15 := by omega
    omega

#print axioms phaseOneAuthenticResidues
#print axioms phaseOnePureHighIndexCut
#print axioms oneFarThreeHighEvenHalfCut
end BB6.F321
