import F321OddSourceTower

namespace BB6.F321

private theorem powPeriodMod (m t h : Nat) (hm : 1<m)
    (ht : 2^t%m=1) :
    2^h%m=2^(h%t)%m := by
  have P (k : Nat) : 2^(t*k)%m=1 := by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt hm]
    | succ k ih =>
      rw [Nat.mul_succ,Nat.pow_add, Nat.mul_mod, ih, ht]
      simp [Nat.mod_eq_of_lt hm]
  calc
    2^h%m = 2^(h%t+t*(h/t))%m :=
      congrArg (fun n : Nat => (2:Nat)^n % m) (Nat.mod_add_div h t).symm
    _ = 2^(h%t)%m := by
      rw [Nat.pow_add, Nat.mul_mod, P]
      simp

private theorem oddFamilyIndex {h U : Nat} (hU : 61*U=12*2^h+35) :
    h%60=33 := by
  have p := powPeriodMod 61 60 h (by decide) (by decide)
  have w : (12*2^(h%60)+35)%61=0 := by omega
  have certify : ∀ j : Fin 60, (12*2^j.val+35)%61=0 → j.val=33 := by decide
  exact certify ⟨h%60,Nat.mod_lt _ (by decide)⟩ w

/-- This cuts an entire existing prepared halting progression. The
ending gate and legal path are needed only to derive these equations. -/
theorem twoFarThenHighPhaseOneFamilyNoRoot {a h U : Nat}
    (hU : 61*U=12*2^h+35) (ha : a+h+6=U+4*2^h) :
    ¬ CounterReach a 1 := by
  intro hr
  have hm := oddFamilyIndex hU
  have hp := powPeriodMod 3 2 h (by decide) (by decide)
  have ho : h%2=1 := by omega
  rw [ho] at hp
  have hm3 : 2^h%3=2 := by simpa using hp
  have h4 : a%4=0 := by omega
  obtain ⟨n,hn,han⟩ := equalOnlyAncestor hr h4
  have modn : n%3=0 := by omega
  have H := authenticCounterPolarity hn
  unfold CounterPolarity at H
  omega

/-- Exact guarded H^h Far Far High endgame from phase one. No member
of this prepared stopping family can come from the authentic seed. -/
theorem phaseOneTwoFarOneHighStopNoRoot {a h u v : Nat}
    (hh : ∀ j<h, highBlockGood a 1 j)
    (ht : run h (a,1)=some (u,v))
    (hf₁ : 3*u+1≤v)
    (_hf₂ : 3*(4*u+6)+1≤v-3*u)
    (hh₁ : ((v-3*u)-3*(4*u+6))+2≤4*(4*u+6)+6)
    (hg : 4*(4*u+6)+6-((v-3*u)-3*(4*u+6))-2
          = 2*((v-3*u)-3*(4*u+6))+4) : ¬ CounterReach a 1 := by
  obtain ⟨floor,sim⟩ := highGuardBlock h a 1 hh
  rw [ht] at sim
  simp only [Option.some.injEq,Prod.mk.injEq] at sim
  exact twoFarThenHighPhaseOneFamilyNoRoot (h:=h) (U:=u+2) (by omega) (by omega)

theorem priorExamplePreparedOnly : ¬ CounterReach 36049561528 1 :=
  twoFarThenHighPhaseOneFamilyNoRoot (h:=33) (U:=1689823199) (by decide) (by decide)

theorem priorExampleReallyStops : run 36 (36049561528,1)=some (18024780788,18024780787) :=
  by decide

/-- The prior H^(12+48k) F H^4 prepared family cannot come from
the seed, even though its immediate Equal parent is a legal tape. -/
theorem oneFarFourHighPreparedFamilyNoRoot {a h U : Nat}
    (hm : h%12=0)
    (hU : 97*U=124*2^h+182) (ha : a+h+6=U+4*2^h) :
    ¬ CounterReach a 1 := by
  intro hr
  have P := powPeriodMod 3 2 h (by decide) (by decide)
  rw [show h%2=0 by omega] at P
  have hp : 2^h%3=1 := by simpa using P
  have h4 : a%4=0 := by omega
  obtain ⟨n,hn,han⟩ := equalOnlyAncestor hr h4
  have h3 : n%3=0 := by omega
  have H := authenticCounterPolarity hn
  unfold CounterPolarity at H
  omega

/-- The prior H^(313+384k) F H^7 prepared family also fails: its
Equal parent's shifted even coordinate has valuation exactly one. -/
theorem oneFarSevenHighPreparedFamilyNoRoot {a h U : Nat}
    (hm : h%16=9)
    (hU : 769*U=1020*2^h+1523) (ha : a+h+6=U+4*2^h) :
    ¬ CounterReach a 1 := by
  intro hr
  have hm4 : 4≤h := by omega
  have div : 16 ∣ 2^h := by
    refine ⟨2^(h-4),?_⟩
    have H : h=h-4+4 := by omega
    calc
      2^h = 2^(h-4+4) := congrArg (fun t : Nat => (2:Nat)^t) H
      _ = 16*2^(h-4) := by rw [Nat.pow_add, show (2:Nat)^4=16 from rfl, Nat.mul_comm]
  obtain ⟨z,hz⟩ := div
  have h4 : a%4=0 := by omega
  obtain ⟨n,hn,han⟩ := equalOnlyAncestor hr h4
  have hv : n+2=2*(4^0*(2*((n+2)/4)+1)) := by simp; omega
  exact noAuthenticEvenSecondOddValuation (a:=n) (d:=n) (by omega) hv hn

#print axioms twoFarThenHighPhaseOneFamilyNoRoot
#print axioms phaseOneTwoFarOneHighStopNoRoot
#print axioms priorExamplePreparedOnly
#print axioms priorExampleReallyStops
#print axioms oneFarFourHighPreparedFamilyNoRoot
#print axioms oneFarSevenHighPreparedFamilyNoRoot

end BB6.F321
