import MixedOldTailUniform
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def h452ShortUniformWrites (b e : Nat) : Nat → List Nat → Prop
  | _,[] => True
  | p,q::qs => dTwoShortWithResidual b qs.length+e+1≤2*p+3 ∧ h452ShortUniformWrites b e q qs

def h452AgedShortPrefix : Nat → List Nat → List Nat → List Nat
  | _,[],P => P
  | p,q::qs,P => h452AgedShortPrefix q qs ((2*p+3)::sweepOlderPrefix 2 P)

theorem h452AgedShortPrefixUniform (b e p : Nat) (ps P : List Nat)
    (H : h452UniformDeposit (dTwoShortWithResidual b ps.length) e P)
    (W : h452ShortUniformWrites b e p ps) :
    h452UniformDeposit b e (h452AgedShortPrefix p ps P) := by
  induction ps generalizing p P with
  | nil => exact H
  | cons q qs ih =>
    let k := dTwoShortWithResidual b qs.length
    have B : h452UniformDeposit (2+4*k) e P := H
    have S := h452UniformSpend (2+4*k) 2 e P (by omega) B (by decide)
    rw [show 2+4*k-2=4*k by omega] at S
    exact ih q ((2*p+3)::sweepOlderPrefix 2 P) ⟨by omega,W.1,S⟩ W.2

theorem h452AgedShortPrefixAfterTerminal (p : Nat) (ps P : List Nat)
    (H : h452UniformDeposit (dTwoShortWithResidual 42 ps.length) 2 P)
    (W : h452ShortUniformWrites 42 2 p ps) :
    h452UniformDeposit 32 2 (sweepOlderPrefix 10 (h452AgedShortPrefix p ps P)) :=
  h452UniformSpend 42 10 2 _ (by decide) (h452AgedShortPrefixUniform 42 2 p ps P H W) (by decide)

theorem h452ClockSweepPrefix (k : Nat) (P R : List Nat) (N : R≠[]) :
    clockSweep k (P++R)=sweepOlderPrefix k P++clockSweep (k*4^P.length) R := by
  induction P generalizing k with
  | nil => simp [sweepOlderPrefix]
  | cons a P ih =>
    have H : P++R≠[] := by simp [N]
    cases EQ : P++R with
    | nil => exact (H EQ).elim
    | cons h T =>
      have E : clockSweep k ((a::P)++R)=(a-k)::clockSweep (4*k) (P++R) := by
        simp only [List.cons_append,EQ,clockSweep]
      rw [E,ih]
      simp only [sweepOlderPrefix,List.length_cons,Nat.pow_succ,List.cons_append]
      rw [show k*(4^P.length*4)=(4*k)*4^P.length by ac_rfl]

theorem h452AgedShortPrefixIndependent (p : Nat) (ps P R : List Nat) (N : R≠[]) :
    ∃ S, S≠[] ∧ (agedShortChainResult p ps (P++R)).2.1=h452AgedShortPrefix p ps P++S := by
  induction ps generalizing p P R with
  | nil => exact ⟨R,N,rfl⟩
  | cons q qs ih =>
    let S := clockSweep (2*4^P.length) R
    have H : S≠[] := by
      intro Z
      have L := clockSweep_length (2*4^P.length) R
      change S.length=_ at L
      rw [Z] at L
      exact N (List.length_eq_zero_iff.mp L.symm)
    change ∃ S', S'≠[] ∧
      (agedShortChainResult q qs ((2*p+3)::clockSweep 2 (P++R))).2.1=
       h452AgedShortPrefix q qs ((2*p+3)::sweepOlderPrefix 2 P)++S'
    rw [h452ClockSweepPrefix 2 P R N]
    simpa only [List.cons_append,S] using ih q ((2*p+3)::sweepOlderPrefix 2 P) S H

theorem h452AgedShortPrefixLength (p : Nat) (ps P : List Nat) :
    (h452AgedShortPrefix p ps P).length=ps.length+P.length := by
  have K (s : Nat) (V : List Nat) : (sweepOlderPrefix s V).length=V.length := by
    induction V generalizing s with
    | nil => rfl
    | cons h V ih => simp only [sweepOlderPrefix,List.length_cons,ih]
  induction ps generalizing p P with
  | nil => simp [h452AgedShortPrefix]
  | cons q qs ih =>
    rw [h452AgedShortPrefix,ih]
    simp only [List.length_cons,K]
    omega

theorem h452CalibratedNewPeelPrefix (p : Nat) (ps P R cS : List Nat) (N : R≠[])
    (H : h452UniformDeposit (dTwoShortWithResidual 42 ps.length) 2 P)
    (W : h452ShortUniformWrites 42 2 p ps)
    (C : cS=clockSweep 10 (agedShortChainResult p ps (P++R)).2.1) :
    h452UniformDeposit 32 2 (cS.take (ps.length+P.length)) := by
  obtain ⟨S,NS,E⟩ := h452AgedShortPrefixIndependent p ps P R N
  rw [C,E,h452ClockSweepPrefix _ _ _ NS]
  have K (s : Nat) (V : List Nat) : (sweepOlderPrefix s V).length=V.length := by
    induction V generalizing s with
    | nil => rfl
    | cons h V ih=>simp only [sweepOlderPrefix,List.length_cons,ih]
  have L : (sweepOlderPrefix 10 (h452AgedShortPrefix p ps P)).length=ps.length+P.length := by
    rw [K,h452AgedShortPrefixLength]
  rw [←L,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  exact h452AgedShortPrefixAfterTerminal p ps P H W

#print axioms h452CalibratedNewPeelPrefix
#print axioms h452AgedShortPrefixIndependent
#print axioms h452AgedShortPrefixAfterTerminal
end BB6.H452
