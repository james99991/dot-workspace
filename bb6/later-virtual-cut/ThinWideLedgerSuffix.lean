import ThinWideLedgerSplit
import ThinD2Protected
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452WideLeadingTake (l m e : Nat) (A : List Nat) (L : l+m≤A.length)
    (B : ∀ (i : Nat) (I : i<m), A[l+i]'(by omega)%2=1 ∧ 4*4^(l+i)+e+1≤A[l+i]'(by omega)) :
    h452UniformDeposit 4 e ((sweepOlderPrefix (4*4^l-4) (A.drop l)).take m) := by
  let V := (sweepOlderPrefix (4*4^l-4) (A.drop l)).take m
  have LV : V.length=m := by
    simp only [V,List.length_take,h452SweepOlderPrefixLength,List.length_drop]
    rw [Nat.min_eq_left (by omega)]
  apply h452UniformDepositFromIndex
  intro i I
  have J : i<m := by change i<V.length at I; omega
  have K : i<(A.drop l).length := by simp only [List.length_drop]; omega
  have E := h452SweepOlderPrefixAt (4*4^l-4) (A.drop l) i K
  simp only [V,List.getElem_take,E,List.getElem_drop]
  have H := B i J
  have P : 4≤(4:Nat)*4^l := by
    have H := Nat.one_le_pow l 4 (by decide)
    omega
  have E0 : (4*4^l-4)*4^i=4*4^(l+i)-4*4^i := by
    rw [Nat.sub_mul,Nat.mul_assoc,←Nat.pow_add]
  rw [E0]
  have LE : (4:Nat)*4^i≤4*4^(l+i) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  omega

private theorem h452ThreeFoldStaysFour (n : Nat) :
    (List.replicate n 3).foldl (fun j k => 4*(j-k)) 4=4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    exact ih

theorem h452WideInputLedgerLast
    (l a e f : Nat) (A Q : List Nat) (T U : List (TokL × Nat))
    (Len : l+Q.length≤A.length)
    (H : H452LeftLedgerInput 4 a A T (List.replicate l 3++Q) f U)
    (Ds : ∀ k∈Q, k≤3)
    (Wide : ∀ (i : Nat) (I : i<Q.length),
      A[l+i]'(by omega)%2=1 ∧ 4*4^(l+i)+e+1≤A[l+i]'(by omega)) :
    ∃ b B V, H452LeftLedgerInput 4 a A T (List.replicate l 3) b V ∧
      H452LeftLedgerInput 4 b B V Q f U ∧ H452LeftLedgerUniform e 4 b V Q f U := by
  have Dig : ∀ k∈List.replicate l 3, k≤3 := by
    intro k K
    have H := List.eq_of_mem_replicate K
    omega
  obtain ⟨b,B,V,B0,B1,Layout,H4⟩ :=
    h452InputLedgerSplit (List.replicate l 3) Q H (by decide) Dig
  simp only [h452ThreeFoldStaysFour,List.length_replicate] at B1 Layout
  have T0 := h452WideLeadingTake l Q.length e A Len Wide
  have M : h452UniformDeposit 4 e (B.take Q.length) := Layout.symm ▸ T0
  exact ⟨b,B,V,B0,B1,h452InputLedgerUniformOnPrefix B1 (by decide) Ds M⟩

#print axioms h452WideLeadingTake
#print axioms h452WideInputLedgerLast
end BB6.H452
