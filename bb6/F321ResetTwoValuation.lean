import F321EvenValuation

namespace BB6.F321

/-- All defined moves writing an even second counter (including resets
to 2) have the same multiplication, and their input counters agree in parity. -/
theorem evenOutputStructure {a d b e : Nat}
    (hs : step a d = some (b,e)) (he : e%2=0) :
    b=4*a+6 ∧ a%2=d%2 := by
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

/-- Holds at every authentic positive move, including the reset boundaries
not covered by the above-reset backward reduction. -/
theorem authenticEvenSecondValuation {a d : Nat} (hr : CounterReach a d) :
    d%2=0 → ∃ k q : Nat, 1≤q ∧ a+2=4^(k+1)*(2*q+1) := by
  induction hr with
  | root => omega
  | @next a d b e _ ht ih =>
    intro he
    obtain ⟨hb,hp⟩ := evenOutputStructure ht he
    have H : b+2=4*(a+2) := by omega
    by_cases h : d%2=0
    · obtain ⟨k,q,hq,hval⟩ := ih h
      refine ⟨k+1,q,hq,?_⟩
      rw [H,hval,Nat.pow_succ 4 (k+1)]
      ac_rfl
    · refine ⟨0,(a+2)/2,by omega,?_⟩
      rw [H,Nat.pow_one]
      omega

private theorem fourValNeTwo {k j p q : Nat} :
    4^k*(2*p+1) ≠ 2*(4^j*(2*q+1)) := by
  induction k generalizing j with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    omega
  | succ k ih =>
    cases j with
    | zero =>
      rw [Nat.pow_succ]
      simp only [Nat.pow_zero,Nat.one_mul]
      rw [Nat.mul_right_comm]
      omega
    | succ j =>
      rw [Nat.pow_succ, Nat.pow_succ]
      rw [Nat.mul_right_comm (4^k), Nat.mul_right_comm (4^j), ← Nat.mul_assoc]
      intro h
      exact ih (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) h)

theorem noAuthenticEvenSecondOddValuation {a d k q : Nat}
    (hd : d%2=0) (ha : a+2=2*(4^k*(2*q+1))) : ¬ CounterReach a d := by
  intro hr
  obtain ⟨j,p,_,h⟩ := authenticEvenSecondValuation hr hd
  exact fourValNeTwo (h.symm.trans ha)

theorem phaseTwoSeventyNotAuthentic : ¬ CounterReach 70 2 :=
  noAuthenticEvenSecondOddValuation (k:=1) (q:=4) (by decide) (by decide)

theorem phaseTwoSeventyReallyStops : run 3 (70,2)=some (38,37) := by decide

theorem phaseTwoNextIsHigh {a : Nat} (hr : CounterReach a 2) :
    10≤a ∧ step a 2 = some (a-4,7) := by
  obtain ⟨k,q,hq,ha⟩ := authenticEvenSecondValuation hr (by decide)
  have hp : 1≤4^k := Nat.one_le_pow _ _ (by decide)
  have he : a+2=4*(4^k*(2*q+1)) := by
    rw [ha,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm 4 (4^k),Nat.mul_assoc]
  have hb : 3≤4^k*(2*q+1) := by
    have H := Nat.mul_le_mul_right (2*q+1) hp
    simp only [Nat.one_mul] at H
    omega
  have hl : 10≤a := by omega
  exact ⟨hl,by rw [step,ite_eq_left (by omega)]; congr 2 <;> omega⟩

/-- Exact obstruction for a whole family of genuine prepared High-only
halting paths in phase two, rather than a bounded sample. -/
theorem phaseTwoPureHighThreeModSixteen {a h x y : Nat}
    (hm : h%16=3) (guards : ∀ j<h, highBlockGood a 2 j)
    (ht : run h (a,2)=some (x,y)) (hg : x=y+1) :
    ¬ CounterReach a 2 := by
  obtain ⟨floor,sim⟩ := highGuardBlock h a 2 guards
  rw [ht] at sim
  simp only [Option.some.injEq,Prod.mk.injEq] at sim
  have P : 16 ∣ 10*2^h := by
    refine ⟨5*2^(h-3),?_⟩
    have hh : h=h-3+3 := by omega
    rw [hh,Nat.pow_add]
    have hn : h-3+3-3=h-3 := by omega
    rw [hn]
    simp only [show (2:Nat)^3=8 from rfl]
    omega
  have hp : 3≤5*2^h := by
    have hp : 0<2^h := Nat.pow_pos (by decide)
    omega
  have hA : a+2+h+5=10*2^h := by omega
  obtain ⟨t,ht⟩ := P
  have hv : a+2=2*(4^1*(2*((a+2)/16)+1)) := by
    simp only [Nat.pow_one]
    omega
  exact noAuthenticEvenSecondOddValuation (by decide) hv

private theorem eightLtPower (j : Nat) : j+8 < 2^(j+4) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j+1+4=j+4+1 by omega, Nat.pow_succ]
    omega

/-- All High-only phase-two terminal anchors are excluded if h+5 has
odd 2-adic valuation. This test extends to arbitrarily many trailing
zeros; it is not the fixed residue check of the smaller theorem. -/
theorem phaseTwoPureHighOddIndexValuation {a h x y k q : Nat}
    (hmin : 3≤h) (hv : h+5=2*(4^k*(2*q+1)))
    (guards : ∀ j<h, highBlockGood a 2 j)
    (ht : run h (a,2)=some (x,y)) (hg : x=y+1) :
    ¬ CounterReach a 2 := by
  obtain ⟨floor,sim⟩ := highGuardBlock h a 2 guards
  rw [ht] at sim
  simp only [Option.some.injEq,Prod.mk.injEq] at sim
  have hp : 3≤5*2^h := by
    have H : 0<2^h := Nat.pow_pos (by decide)
    omega
  have hm : a+2+h+5=10*2^h := by omega
  have h4 : 4^k=2^(2*k) := by rw [Nat.pow_mul]
  have lh : 2^(2*k+1) ≤ h+5 := by
    rw [Nat.pow_succ,← h4,hv]
    have H := Nat.mul_le_mul_left (4^k) (show 2≤2*(2*q+1) by omega)
    rw [Nat.mul_left_comm 2 (4^k)]
    exact H
  have hh : h+5 < 2^(h+1) := by
    have H := eightLtPower (h-3)
    rwa [show h-3+8=h+5 by omega,show h-3+4=h+1 by omega] at H
  have hb : 2*k+1≤h := by
    by_cases z : 2*k+1≤h
    · exact z
    ·
      have H := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤2*k+1 by omega)
      omega
  let t := h-(2*k+1)
  have th : h=2*k+(t+1) := by dsimp [t]; omega
  have big : 10*2^h=(2*4^k)*(2*(5*2^t)) := by
    rw [th,Nat.pow_add,← h4,Nat.pow_succ 2 t]
    simp only [Nat.mul_assoc]
    have H : 10*(4^k*(2^t*2)) = (2*4^k)*(2*(5*2^t)) := by
      calc
        _ = (10*2)*(4^k*2^t) := by ac_rfl
        _ = (2*2*5)*(4^k*2^t) := by rfl
        _ = _ := by ac_rfl
    simpa only [Nat.mul_assoc] using H
  have eq : a+2+(2*4^k)*(2*q+1)=(2*4^k)*(2*(5*2^t)) := by
    calc
      _ = a+2+(h+5) := by rw [Nat.mul_assoc,← hv]
      _ = 10*2^h := by omega
      _ = _ := big
  have hpos : 0<2*4^k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hl : 2*q+1≤2*(5*2^t) := Nat.le_of_mul_le_mul_left (by omega) hpos
  have hv' : a+2=2*(4^k*(2*(5*2^t-q-1)+1)) := by
    rw [← Nat.mul_assoc 2 (4^k),show 2*(5*2^t-q-1)+1=2*(5*2^t)-(2*q+1) by omega,
      Nat.mul_sub]
    omega
  exact noAuthenticEvenSecondOddValuation (by decide) hv'

#print axioms phaseTwoPureHighOddIndexValuation
#print axioms phaseTwoPureHighThreeModSixteen
#print axioms phaseTwoNextIsHigh
#print axioms evenOutputStructure
#print axioms authenticEvenSecondValuation
#print axioms noAuthenticEvenSecondOddValuation
#print axioms phaseTwoSeventyNotAuthentic
#print axioms phaseTwoSeventyReallyStops
end BB6.F321
