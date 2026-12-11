import F321ResetTwoValuation

namespace BB6.F321

/-- The non-seed reachable states are in one of two parity classes.
The seed is separated because its only successor is Equal. -/
def CounterPolarity (a d : Nat) : Prop :=
  (d%3=1 ∧ a%2=0 ∧ d%2=1) ∨ (d%3=2 ∧ a%2=d%2)

theorem stepPreservesCounterPolarity {a d x y : Nat}
    (h : CounterPolarity a d) (hs : step a d = some (x,y)) :
    CounterPolarity x y := by
  unfold CounterPolarity at *
  unfold step at hs
  split at hs
  · simp only [Option.some.injEq,Prod.mk.injEq] at hs
    rcases h with h | h <;> omega
  · split at hs
    · contradiction
    · split at hs
      · simp only [Option.some.injEq,Prod.mk.injEq] at hs
        omega
      · split at hs
        · simp only [Option.some.injEq,Prod.mk.injEq] at hs
          rcases h with h | h <;> omega
        · split at hs <;> simp only [Option.some.injEq,Prod.mk.injEq] at hs <;> omega

theorem authenticCounterPolarity {a d : Nat} (hr : CounterReach a d) :
    (a=1 ∧ d=1) ∨ CounterPolarity a d := by
  induction hr with
  | root => exact Or.inl ⟨rfl,rfl⟩
  | @next a d b e _ ht ih =>
    rcases ih with ⟨rfl,rfl⟩ | hp
    · have hOne : step 1 1 = some (6,1) := by decide
      rw [hOne] at ht
      simp only [Option.some.injEq,Prod.mk.injEq] at ht
      obtain ⟨rfl,rfl⟩ := ht
      exact Or.inr (by unfold CounterPolarity; decide : CounterPolarity 6 1)
    · exact Or.inr (stepPreservesCounterPolarity hp ht)

theorem authenticGateOneModSix {d : Nat} (hr : CounterReach (d+1) d) :
    d%6=1 := by
  have H := authenticCounterPolarity hr
  unfold CounterPolarity at H
  omega

private theorem oddOutputIsHigh {a d b e : Nat}
    (hs : step a d = some (b,e)) (hb : b%2=1) :
    d+2≤a ∧ b=a-d-2 ∧ e=2*d+3 := by
  unfold step at hs
  split at hs
  · simp only [Option.some.injEq,Prod.mk.injEq] at hs
    omega
  · split at hs
    · contradiction
    · split at hs
      · simp only [Option.some.injEq,Prod.mk.injEq] at hs
        omega
      · split at hs
        · simp only [Option.some.injEq,Prod.mk.injEq] at hs
          omega
        · split at hs <;> simp only [Option.some.injEq,Prod.mk.injEq] at hs <;> omega

/-- An odd first coordinate forces the second to be one mod four.
An even second coordinate at the High parent would force its first
coordinate even as well, by the even-output structure theorem. -/
theorem authenticOddFirstModFour {a d : Nat} (hr : CounterReach a d) (ha : a%2=1) :
    d%4=1 := by
  cases hr with
  | root => decide
  | @next x y b e hx hs =>
    obtain ⟨hl,hab,he⟩ := oddOutputIsHigh hs ha
    by_cases hy : y%2=0
    · obtain ⟨k,q,_,ht⟩ := authenticEvenSecondValuation hx hy
      have H : x+2=4*(4^k*(2*q+1)) :=
        ht.trans (by rw [Nat.pow_succ]; ac_rfl)
      omega
    · omega

/-- Above the two reset values every backward step in an even tower
is forced Far. Flatten the whole tower, parameterized by any k.
Keeping the sum equation avoids truncated Nat subtraction. -/
theorem peelFarTower (k : Nat) {a d U : Nat} (hr : CounterReach a d)
    (hg : 2<d) (hd : d%2=0) (hU : a+2=4^k*U) :
    ∃ b e, CounterReach b e ∧ b+2=U ∧ b+e+6*k=a+d := by
  induction k generalizing a d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at hU
    exact ⟨a,d,hr,hU,by omega⟩
  | succ k ih =>
    cases hr with
    | root => omega
    | @next x y b e hx hs =>
      obtain ⟨hb,hy⟩ := evenAboveResetInverse hs hd hg
      have ht : x+2=4^k*U := by
        have H : a+2=4*(4^k*U) := hU.trans (by rw [Nat.pow_succ]; ac_rfl)
        omega
      cases k with
      | zero =>
        simp only [Nat.pow_zero,Nat.one_mul] at ht
        exact ⟨x,y,hx,ht,by omega⟩
      | succ j =>
        have H : x+2=4*(4^j*U) := ht.trans (by rw [Nat.pow_succ]; ac_rfl)
        have hpar : y%2=0 := by omega
        obtain ⟨p,q,hpq,ht',hsum⟩ := ih hx (by omega) hpar ht
        exact ⟨p,q,hpq,ht',by omega⟩

/-- Extra restriction on the odd part, at arbitrary 4-adic depth. -/
theorem evenAboveResetOddSource {a d U k : Nat} (hr : CounterReach a d)
    (hg : 2<d) (hd : d%2=0) (hU : a+2=4^k*U) (ho : U%2=1) :
    (a+d)%4=(U-1+6*k)%4 := by
  obtain ⟨b,e,hb,hbU,hSum⟩ := peelFarTower k hr hg hd hU
  have he := authenticOddFirstModFour hb (by omega)
  omega

/-- For d=2e+3 with e even, the gate has exactly one possible parent,
namely High from (3e+6,e). -/
theorem gateEvenHighParent {d e : Nat} (hr : CounterReach (d+1) d)
    (hd : d=2*e+3) (he : e%2=0) : CounterReach (3*e+6) e := by
  rcases inverseAboveReset hr (by omega) with ⟨_,hH⟩ | ⟨hF,_,_⟩
  · have hh : (d-3)/2=e := by omega
    rw [hh] at hH
    have H : d+1+e+2=3*e+6 := by omega
    rwa [H] at hH
  · omega

/-- A new obstruction at the halt diagonal, rather than only at prepared
reset states. Here U is the exact odd part after peeling k Far moves. -/
theorem gateOddSourceMismatch {d e k U : Nat}
    (hd : d=2*e+3) (he : e%2=0) (hg : 2<e)
    (ha : 3*e+8=4^k*U) (hu : U%2=1)
    (bad : (U+2*k)%4≠3) : ¬ CounterReach (d+1) d := by
  intro hr
  have hp := gateEvenHighParent hr hd he
  have H := evenAboveResetOddSource hp hg he
    (by omega : 3*e+6+2=4^k*U) hu
  omega

theorem gateTwentySevenModThirtyTwoNotAuthentic {d : Nat} (hm : d%32=27) :
    ¬ CounterReach (d+1) d := by
  let e := (d-3)/2
  have he : e%16=12 := by dsimp [e]; omega
  have hg : 2<e := by omega
  let U := (3*e+8)/4
  have hU : 3*e+8=4*U := by dsimp [U]; omega
  have hr : U%4=3 := by dsimp [U]; omega
  exact gateOddSourceMismatch (e:=e) (k:=1) (U:=U)
    (by dsimp [e]; omega) (by omega) hg (by simpa using hU) (by omega) (by omega)

/-- Pull the same obstruction through a phase-one Equal reset. -/
theorem equalResetOddSourceMismatch {a n k U : Nat}
    (hm : a%4=0) (ha : a=2*n+4) (hn : 2<n) (he : n%2=0)
    (hU : n+2=4^k*U) (ho : U%2=1)
    (bad : (U+2*k)%4≠1) : ¬ CounterReach a 1 := by
  intro hr
  obtain ⟨p,hp,h⟩ := equalOnlyAncestor hr hm
  have hh : p=n := by omega
  subst p
  have H := evenAboveResetOddSource hp hn he hU ho
  omega

/-- Every legal High-only stop of this index class is prepared only,
even though its diagonal grandparent satisfies the old even-valuation rule. -/
theorem phaseOnePureHighEighteenModThirtyTwo {a h x y : Nat}
    (hm : h%32=18) (guards : ∀ j<h, highBlockGood a 1 j)
    (ht : run h (a,1)=some (x,y)) (hg : x=y+1) : ¬ CounterReach a 1 := by
  obtain ⟨floor,sim⟩ := highGuardBlock h a 1 guards
  rw [ht] at sim
  simp only [Option.some.injEq,Prod.mk.injEq] at sim
  have big : 4≤4*2^h := by
    have H : 0<2^h := Nat.pow_pos (by decide)
    omega
  have eq : a+6+h=8*2^h := by omega
  have div : 32 ∣ 8*2^h := by
    obtain ⟨z,hz⟩ : 4 ∣ 2^h := by
      refine ⟨2^(h-2),?_⟩
      have hh : h=h-2+2 := by omega
      calc
        2^h = 2^(h-2+2) := congrArg (fun t : Nat => (2:Nat)^t) hh
        _ = 4*2^(h-2) := by rw [Nat.pow_add, show (2:Nat)^2=4 from rfl, Nat.mul_comm]
    exact ⟨z,by omega⟩
  obtain ⟨z,hz⟩ := div
  let n := (a-4)/2
  have hn : n%16=2 := by dsimp [n]; omega
  have bound : 2<n := by
    have L : (2:Nat)^18≤2^h := Nat.pow_le_pow_right (by decide) (by omega)
    have hlarge : h+8<2^h := by
      have H : ∀ j : Nat, j+8+18<2^(j+18) := by
        intro j
        induction j with
        | zero => decide
        | succ j ih =>
          rw [show j+1+18=j+18+1 by omega,Nat.pow_succ]
          omega
      have H' := H (h-18)
      rw [show h-18+18=h by omega] at H'
      omega
    dsimp [n]
    omega
  let U := (n+2)/4
  have hU : n+2=4*U := by dsimp [U]; omega
  have odd : U%4=1 := by dsimp [U]; omega
  exact equalResetOddSourceMismatch (n:=n) (k:=1) (U:=U)
    (by omega) (by dsimp [n]; omega) bound (by omega) (by simpa using hU)
    (by omega) (by omega)

theorem preparedGateNinetyOne : run 2 (33,143)=some (92,91) := by decide

theorem gateNinetyOneNotAuthentic : ¬ CounterReach 92 91 :=
  gateTwentySevenModThirtyTwoNotAuthentic (by decide)

#print axioms authenticCounterPolarity
#print axioms authenticGateOneModSix
#print axioms authenticOddFirstModFour
#print axioms peelFarTower
#print axioms evenAboveResetOddSource
#print axioms gateOddSourceMismatch
#print axioms gateTwentySevenModThirtyTwoNotAuthentic
#print axioms phaseOnePureHighEighteenModThirtyTwo
end BB6.F321
