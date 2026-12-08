import ThinWideLedger
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem h452SweepOlderPrefixTake (s i : Nat) (A : List Nat) :
    (sweepOlderPrefix s A).take i=sweepOlderPrefix s (A.take i) := by
  induction i generalizing s A with
  | zero => rfl
  | succ i ih =>
    cases A with
    | nil => rfl
    | cons h A => simp only [sweepOlderPrefix,List.take_succ_cons,ih]

theorem h452InputLedgerUniformOnPrefix {s a e : Nat} {A : List Nat}
    {T U : List (TokL × Nat)} {ds : List Nat} {f : Nat}
    (H : H452LeftLedgerInput s a A T ds f U)
    (J : 4≤s) (D : ∀ k∈ds, k≤3)
    (B : h452UniformDeposit s e (A.take ds.length)) :
    H452LeftLedgerUniform e s a T ds f U := by
  induction H generalizing e with
  | nil => exact .nil _ _ _ _
  | @cons s a k A T ds f U b H ih =>
    have B0 : s+e+1≤2*b+5 := by exact B.2.1
    have B1 : h452UniformDeposit (4*s) e (A.take ds.length) := B.2.2
    have K : k≤3 := D k (by simp)
    have E : 4*s-4*k=4*(s-k) := by omega
    have B2 := h452UniformSpend (4*s) (4*k) e (A.take ds.length) (by omega) B1 (by omega)
    rw [E,←h452SweepOlderPrefixTake] at B2
    exact .cons b B0 (ih (by omega) (by intro k I; exact D k (by simp [I])) B2)

private theorem h452DigitFoldBound (P : List Nat) (s : Nat) :
    P.foldl (fun j k => 4*(j-k)) s≤s*4^P.length := by
  have H := h452LoadedDigitBillTakeLe s P.length P
  simpa only [List.take_length] using H

theorem h452InputLedgerSplit {s a f : Nat} {A : List Nat} {T U : List (TokL × Nat)}
    (P Q : List Nat) (H : H452LeftLedgerInput s a A T (P++Q) f U)
    (S : 4≤s) (Bounds : ∀ k∈P, k≤3) :
    let j := P.foldl (fun j k => 4*(j-k)) s
    ∃ b B V, H452LeftLedgerInput s a A T P b V ∧ H452LeftLedgerInput j b B V Q f U ∧
      B=sweepOlderPrefix (s*4^P.length-j) (A.drop P.length) ∧ 4≤j := by
  induction P generalizing s a A T with
  | nil =>
    refine ⟨a,A,T,.nil _ _ _ _,H,?_,S⟩
    change A=sweepOlderPrefix (s*1-s) A
    simp only [Nat.mul_one,Nat.sub_self]
    have Z (X : List Nat) : sweepOlderPrefix 0 X=X := by
      induction X with
      | nil => rfl
      | cons h X ih => simp only [sweepOlderPrefix,Nat.mul_zero,Nat.sub_zero,ih]
    exact (Z A).symm
  | cons k P ih =>
    have K : k≤3 := Bounds k (by simp)
    rw [List.cons_append] at H
    cases H with
    | @cons s a k A T ds f U b H =>
      have J : 4*(s-k)+4*k=4*s := by omega
      obtain ⟨c,B,V,P0,Q0,E,G⟩ := ih H (by omega) (by intro k M; exact Bounds k (by simp [M]))
      let j' := P.foldl (fun j k => 4*(j-k)) (4*(s-k))
      refine ⟨c,B,V,.cons b P0,Q0,?_,G⟩
      change B=sweepOlderPrefix (s*4^(P.length+1)-j') (A.drop P.length)
      change B=sweepOlderPrefix (4*(s-k)*4^P.length-j') ((sweepOlderPrefix (4*k) A).drop P.length) at E
      rw [E,h452SweepOlderPrefixDrop,h452SweepOlderPrefixAdd]
      congr 1
      have W : j'≤(4*(s-k))*4^P.length := h452DigitFoldBound _ _
      have F : (4*(s-k))*4^P.length+(4*k)*4^P.length=s*4^(P.length+1) := by
        rw [←Nat.add_mul,J,Nat.pow_succ]
        ac_rfl
      omega

#print axioms h452InputLedgerUniformOnPrefix
#print axioms h452InputLedgerSplit
end BB6.H452
