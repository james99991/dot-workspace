import ThinStartupHealthDef
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452NormalizeTallHealthOfIndices (k : Nat) (R : List Nat) (N : R≠[])
    (Parity : ∀ (i : Nat) (I : i<R.length), R[i]%2=1)
    (Pay : ∀ (i : Nat) (I : i<R.length), i+1<R.length → k*4^i+9≤R[i]) :
    h452NormalizeTallHealth k R := by
  induction R generalizing k with
  | nil => exact (N rfl).elim
  | cons h R ih =>
    cases R with
    | nil => exact Parity 0 (by simp)
    | cons h' R =>
      refine ⟨Parity 0 (by simp),?_ ,ih (4*k) (by simp) ?_ ?_⟩
      · have P := Pay 0 (by simp) (by simp)
        change k*1+9≤h at P
        omega
      · intro i I
        exact Parity (i+1) (by simp only [List.length_cons] at I ⊢; omega)
      · intro i I C
        have K := Pay (i+1) (by simp only [List.length_cons] at I ⊢; omega)
          (by simp only [List.length_cons] at C ⊢; omega)
        rw [(Nat.pow_succ 4 i),show k*(4^i*4)=(4*k)*4^i by ac_rfl] at K
        exact K

theorem h452NormalizeProtectedVirtualIndices
    (P Q : List Nat) (LP : P.length=344) (LQ : Q.length=7)
    (Parity : ∀ w∈P++Q, w%2=1)
    (Before : ∀ (i : Nat) (I : i<P.length), 2340267520*4^i+9≤P[i])
    (After : ∀ (i : Nat) (I : i<Q.length), i<6 → 2340267520*4^(i+345)+9≤Q[i]) :
    h452NormalizeTallHealth 2340267520 (P++(2340267520*4^344+9)::Q) := by
  let w := 2340267520*4^344+9
  apply h452NormalizeTallHealthOfIndices _ _ (by simp)
  · intro i I
    by_cases C : i<P.length
    · simp only [List.getElem_append_left C]
      exact Parity _ (List.mem_append.mpr (Or.inl (List.getElem_mem C)))
    simp only [List.getElem_append_right (by omega : P.length≤i)]
    by_cases D : i=344
    · have R : (2340267520*4^344+9:Nat)%2=1 := by decide +kernel
      simpa only [D,LP,Nat.sub_self,List.getElem_cons_zero] using R
    · have E : i-P.length=(i-345)+1 := by omega
      simp only [E,List.getElem_cons_succ]
      exact Parity _ (List.mem_append.mpr (Or.inr (List.getElem_mem _)))
  · intro i I B
    by_cases C : i<P.length
    · simp only [List.getElem_append_left C]
      exact Before i C
    simp only [List.getElem_append_right (by omega : P.length≤i)]
    by_cases D : i=344
    · simp only [D,LP,Nat.sub_self,List.getElem_cons_zero,Nat.le_refl]
    · have E : i-P.length=(i-345)+1 := by omega
      simp only [List.length_append,List.length_cons,LP,LQ] at B
      simp only [E,List.getElem_cons_succ]
      have N := After (i-345) (by omega) (by omega)
      simpa only [show i-345+345=i by omega] using N

theorem h452NormalizeStartupVirtualFromRight
    (V : List Nat) (LV : V.length=352)
    (Mark : V[344]?.getD 0=2340267520*4^344-25)
    (Odd : ∀ w∈V, w%2=1)
    (Before : ∀ i : Nat, i<344 → 2340267520*4^i+9≤V[i]?.getD 0)
    (After : ∀ i : Nat, 345≤i → i≤350 → 2340267520*4^i+9≤V[i]?.getD 0) :
    ∃ (P Q : List Nat), P.length=344 ∧ Q.length=7 ∧
      V=P++(2340267520*4^P.length-25)::Q ∧
      h452NormalizeTallHealth 2340267520 (P++(2340267520*4^P.length+9)::Q) := by
  let P := V.take 344
  have LP : P.length=344 := by simp [P,LV]
  cases E : V.drop 344 with
  | nil =>
    have H := congrArg List.length E
    simp [LV] at H
  | cons h Q =>
    have LQ : Q.length=7 := by
      have H := congrArg List.length E
      simp only [LV,List.length_drop,List.length_cons] at H
      omega
    have Concat : V=P++h::Q := by simp only [P,←E,List.take_append_drop]
    have RE : h=2340267520*4^344-25 := by
      have H := congrArg List.head? E
      simp only [List.head?_drop,List.head?_cons] at H
      simpa only [H,Option.getD_some] using Mark
    refine ⟨P,Q,LP,LQ,?_,?_⟩
    · simpa only [LP,RE] using Concat
    rw [LP]
    apply h452NormalizeProtectedVirtualIndices P Q LP LQ
    · intro w M
      apply Odd
      rw [Concat]
      rcases List.mem_append.mp M with M | M
      · exact List.mem_append.mpr (Or.inl M)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ M))
    · intro i I
      have K := Before i (by omega)
      have I' : i<V.length := by omega
      simpa only [List.getElem?_eq_getElem I',Option.getD_some,P,List.getElem_take] using K
    · intro i I B
      have K := After (345+i) (by omega) (by omega)
      rw [Concat,List.getElem?_append_right (by omega : P.length≤345+i)] at K
      simp only [LP,List.getElem?_cons_succ,show i+345-344=i+1 by omega,List.getElem?_cons_succ,
        List.getElem?_eq_getElem I,Option.getD_some,Nat.add_comm 345 i] at K
      exact K

#print axioms h452NormalizeStartupVirtualFromRight
#print axioms h452NormalizeTallHealthOfIndices
#print axioms h452NormalizeProtectedVirtualIndices
end BB6.H452
