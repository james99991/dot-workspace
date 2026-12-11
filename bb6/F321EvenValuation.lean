import F321

namespace BB6.F321

/-- Only defined authentic counter steps, starting at the exact counter seed. -/
inductive CounterReach : Nat → Nat → Prop
  | root : CounterReach 1 1
  | next {a d b e : Nat} :
      CounterReach a d → step a d = some (b,e) → CounterReach b e

/-- When both output coordinates are even and the second is above the
reset levels, only Far can be the predecessor. -/
theorem evenAboveResetInverse {a d b e : Nat}
    (hs : step a d = some (b,e)) (he : e % 2 = 0) (hg : 2 < e) :
    b = 4*a+6 ∧ d = e+3*a := by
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

/-- The full power of two dividing a+2 must have even exponent when both
coordinates are even and d is beyond the two reset values. Unlike fixed
congruences this controls arbitrarily deep forced Far predecessors. -/
theorem authEvenHasFourValuation {a d : Nat} (hr : CounterReach a d) :
    a % 2 = 0 → d % 2 = 0 → 2 < d →
    ∃ k q : Nat, a+2 = 4^k*(2*q+1) := by
  induction hr with
  | root => omega
  | @next a d b e _ ht ih =>
    intro _ he hg
    obtain ⟨hb,hd⟩ := evenAboveResetInverse ht he hg
    by_cases h : a % 2 = 0
    · have hp : d % 2 = 0 := by omega
      have hh : 2 < d := by omega
      obtain ⟨k,q,hval⟩ := ih h hp hh
      refine ⟨k+1,q,?_⟩
      rw [hb, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 4 (2*q+1), ← Nat.mul_assoc, ← hval]
      omega
    · refine ⟨1,(a+2)/2,?_⟩
      rw [hb]
      omega

private theorem fourValCannotBeTwice {k j p q : Nat} :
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

/-- An unbounded family of authentic unreachable counter states. -/
theorem evenOddValuationNotAuthentic {a d k q : Nat}
    (ha : a+2 = 2*(4^k*(2*q+1))) (hd : d%2=0) (hg : 2<d) :
    ¬ CounterReach a d := by
  intro hr
  have he : a%2=0 := by omega
  obtain ⟨j,p,h⟩ := authEvenHasFourValuation hr he hd hg
  exact fourValCannotBeTwice (h.symm.trans ha)

theorem counterRunReach (m : Nat) (a d b e : Nat) (hr : CounterReach a d)
    (hx : run m (a,d) = some (b,e)) : CounterReach b e := by
  induction m generalizing a d with
  | zero =>
    simp [run] at hx
    obtain ⟨rfl,rfl⟩ := hx
    exact hr
  | succ m ih =>
    cases hs : step a d with
    | none => simp [run,hs] at hx
    | some p =>
      obtain ⟨x,y⟩ := p
      simp only [run,hs,Option.bind_some] at hx
      exact ih x y (.next hr hs) hx

/-- A phase-one authentic state with a divisible by four can only come
from an Equal step, not a Far or Middle step. -/
theorem equalOnlyAncestor {a : Nat} (hr : CounterReach a 1) (ha : a%4=0) :
    ∃ n : Nat, CounterReach n n ∧ a=2*n+4 := by
  cases hr with
  | root => omega
  | @next x y b e hp hh =>
    unfold step at hh
    split at hh
    · simp only [Option.some.injEq,Prod.mk.injEq] at hh
      omega
    · split at hh
      · contradiction
      · rename_i hne heq
        split at hh
        · rename_i hxy
          subst y
          simp only [Option.some.injEq,Prod.mk.injEq] at hh
          exact ⟨x,hp,hh.1.symm⟩
        · split at hh
          · simp only [Option.some.injEq,Prod.mk.injEq] at hh
            omega
          · split at hh <;> simp only [Option.some.injEq,Prod.mk.injEq] at hh <;> omega

/-- Pulls the unbounded odd-valuation obstruction through the Equal
reset edge. The candidate n is uniquely fixed by the target a. -/
theorem equalOutputOddValuationNotAuthentic {a n k q : Nat}
    (phase : a%4=0) (ha : a=2*n+4) (hn : 2<n)
    (hv : n+2=2*(4^k*(2*q+1))) : ¬ CounterReach a 1 := by
  intro hr
  obtain ⟨j,hj,hx⟩ := equalOnlyAncestor hr phase
  have he : j=n := by omega
  subst j
  exact evenOddValuationNotAuthentic hv (by omega) hn hj

/-- A terminal point whose positive d is even has no authentic predecessor:
High always writes an odd d, and Far always writes an even a. -/
theorem gateEvenNotAuthentic {d : Nat} (hd : d%2=0) :
    ¬ CounterReach (d+1) d := by
  intro hr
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
            omega
          · split at hh <;> simp only [Option.some.injEq,Prod.mk.injEq] at hh <;> omega

/-- At d=2e+3 with e even, the gate a=d+1 has a divisible by four,
so Far cannot be its predecessor. The High parent is exactly (3e+6,e).
This pulls the arbitrary-depth Far obstruction all the way to the gate. -/
theorem gateOddValuationNotAuthentic {d e k q : Nat}
    (hd : d=2*e+3) (he : e%2=0) (hg : 2<e)
    (hv : 3*e+8=2*(4^k*(2*q+1))) : ¬ CounterReach (d+1) d := by
  intro hr
  cases hr with
  | @next x y b f hp hh =>
    unfold step at hh
    split at hh
    · simp only [Option.some.injEq,Prod.mk.injEq] at hh
      have hy : y=e := by omega
      have hx : x=3*e+6 := by omega
      subst y
      subst x
      exact evenOddValuationNotAuthentic (by omega : 3*e+6+2=2*(4^k*(2*q+1))) he hg hp
    · split at hh
      · contradiction
      · split at hh
        · simp only [Option.some.injEq,Prod.mk.injEq] at hh
          omega
        · split at hh
          · simp only [Option.some.injEq,Prod.mk.injEq] at hh
            omega
          · split at hh <;> simp only [Option.some.injEq,Prod.mk.injEq] at hh <;> omega

theorem counterEvenDRequiresFour {a d : Nat} (hr : CounterReach a d)
    (hd : d%2=0) (hg : 2<d) : (a+2)%4=0 := by
  cases hr with
  | root => omega
  | @next x y b e _ ht =>
    obtain ⟨hb,_⟩ := evenAboveResetInverse ht hd hg
    omega

/-- All above-reset inverse candidates, with exact integer operations. -/
theorem inverseAboveReset {a d : Nat} (hr : CounterReach a d) (hg : 2<d) :
    (d%2=1 ∧ CounterReach (a+(d-3)/2+2) ((d-3)/2)) ∨
    ((a+2)%4=0 ∧ 6≤a ∧ CounterReach ((a-6)/4) (d+3*((a-6)/4))) := by
  cases hr with
  | root => omega
  | @next x y b e hp hh =>
    unfold step at hh
    split at hh
    · simp only [Option.some.injEq,Prod.mk.injEq] at hh
      have hy : (d-3)/2=y := by omega
      have hx : a+(d-3)/2+2=x := by omega
      exact Or.inl ⟨by omega,by rw [hx,hy]; exact hp⟩
    · split at hh
      · contradiction
      · split at hh
        · simp only [Option.some.injEq,Prod.mk.injEq] at hh
          omega
        · split at hh
          · simp only [Option.some.injEq,Prod.mk.injEq] at hh
            have hx : (a-6)/4=x := by omega
            have hy : d+3*((a-6)/4)=y := by omega
            exact Or.inr ⟨by omega,by omega,by rw [hy,hx]; exact hp⟩
          · split at hh <;> simp only [Option.some.injEq,Prod.mk.injEq] at hh <;> omega

/-- Pulls back through both actual predecessors of the terminal class.
The Far arm would have even d and odd a; the H arm forces a further H
and then also has even d and odd a. -/
theorem gateOneModEightNotAuthentic {d : Nat} (hd : d%8=1) (hg : 17<d) :
    ¬ CounterReach (d+1) d := by
  intro hr
  rcases inverseAboveReset hr (by omega) with ⟨_,hH⟩ | ⟨_,hmin,hF⟩
  · rcases inverseAboveReset hH (by omega) with ⟨_,hHH⟩ | ⟨hF,_,_⟩
    · have h := counterEvenDRequiresFour hHH (by omega) (by omega)
      omega
    · omega
  · have h := counterEvenDRequiresFour hF (by omega) (by omega)
    omega

#print axioms gateOneModEightNotAuthentic
#print axioms inverseAboveReset
#print axioms gateEvenNotAuthentic
#print axioms gateOddValuationNotAuthentic
#print axioms equalOutputOddValuationNotAuthentic
#print axioms counterRunReach
#print axioms evenAboveResetInverse
#print axioms authEvenHasFourValuation
#print axioms evenOddValuationNotAuthentic
end BB6.F321
