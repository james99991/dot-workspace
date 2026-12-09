import H452NextLatePeelSource
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

private theorem repeatAppend (n m : Nat) :
    List.replicate (n+m) 3=List.replicate n 3++List.replicate m 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega]
    simp only [List.replicate_succ,List.cons_append,ih]

theorem h452LateRepeatKeepsSlope (n : Nat) :
    (List.replicate n 3).foldl (fun j k => 4*(j-k)) 4=4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ,List.foldl_cons,show (4:Nat)*(4-3)=4 by decide] using ih

/-- At each index of the repeated 3 part, the next stored control
comes from one known original width, not an arbitrary witness. -/
theorem h452LateRepeatDeposit {a f : Nat} {A : List Nat} {T U : List (TokL × Nat)}
    (i n : Nat) (Q : List Nat) (I : i<n)
    (H : H452LeftLedgerInput 4 a A T (List.replicate n 3++Q) f U) :
    ∃ (K : i<A.length) (b c : Nat) (R : List Nat) (V : List (TokL × Nat)),
      2*(c-1)=A[i]'K-4*4^i-3 ∧
      H452LeftLedgerInput 4 a A T (List.replicate i 3) b V ∧
      H452LeftLedgerInput 4 (2*c) (sweepOlderPrefix 12 R)
        (tallChildSuffix b V 3) (List.replicate (n-i-1) 3++Q) f U := by
  have E : List.replicate n 3++Q=
      List.replicate i 3++3::(List.replicate (n-i-1) 3++Q) := by
    conv => lhs; rw [show n=i+(n-i-1+1) by omega]
    rw [repeatAppend,List.replicate_succ,List.append_assoc,List.cons_append]
  rw [E] at H
  have D : ∀ d∈List.replicate i 3, d≤3 := by
    intro d M
    have := List.eq_of_mem_replicate M
    omega
  obtain ⟨K,b,c,R,V,Exact,Early,Late⟩ :=
    h452LatePeelIndexedSource (List.replicate i 3) (List.replicate (n-i-1) 3++Q) 3 H (by decide) D
  simp only [h452LateRepeatKeepsSlope,List.length_replicate,show (4:Nat)*(4-3)=4 by decide,
    show ∀ x : Nat, 2*x+3-3=2*x by omega,show (4:Nat)*3=12 by decide] at K Exact Late
  have Pos : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  refine ⟨K,b,c,R,V,?_,Early,Late⟩
  omega

/-- For a chronological deposit coming from depth q≥1, the three-round
bill reduces exactly to one threshold at the undebited second peel. -/
theorem h452LateRepeatDepositFunds (q A w : Nat) (Q : 1≤q)
    (W : w=A-4*4^q-3) :
    192*4^(q-1)-2≤w ↔ 52*4^q+1≤A := by
  have E : (4:Nat)^q=4^(q-1)*4 := by
    conv => lhs; rw [show q=q-1+1 by omega,Nat.pow_succ]
  have Pos : 1≤(4:Nat)^(q-1) := Nat.one_le_pow _ _ (by decide)
  rw [E] at W ⊢
  omega

#print axioms h452LateRepeatDeposit
#print axioms h452LateRepeatDepositFunds
end BB6.H452
