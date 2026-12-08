section

private theorem debitVectorLen (xs : List Nat) :
    (dTwoDebitVector xs).length=xs.length := by
  induction xs <;> simp [dTwoDebitVector, *]

private theorem debitVectorMark (L T : List Nat) (w : Nat) :
    ∃ B, dTwoDebitVector (L++w::T)=
      B++(w-56*4^T.length)::dTwoDebitVector T := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons v L ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨(v-56*4^(L++w::T).length)::B, ?_⟩
    simp [dTwoDebitVector, hB]

private theorem checkVectorMark (L T : List Nat) (w : Nat)
    (H : dTwoCheckVector (L++w::T)=true) :
    76*4^T.length+2≤w := by
  induction L with
  | nil =>
    simp only [List.nil_append,dTwoCheckVector,Bool.and_eq_true,decide_eq_true_eq] at H
    exact H.1.1
  | cons v L ih =>
    simp only [List.cons_append,dTwoCheckVector,Bool.and_eq_true] at H
    exact ih H.2

private theorem nextMark (p : DTwoArithmetic) (L T : List Nat) (w : Nat)
    (e : p.tailWidths=L++w::T) :
    ∃ B, p.next.tailWidths=B++(w-56*4^T.length)::dTwoDebitVector T := by
  obtain ⟨B,hB⟩ := debitVectorMark L T w
  refine ⟨(p.head+2-dTwoHeadCharge p.q)::B, ?_⟩
  simp only [DTwoArithmetic.next, e, hB, List.cons_append]

private theorem markedOrdinaryLimit (k : Nat) (p : DTwoArithmetic)
    (L T : List Nat) (w : Nat) (e : p.tailWidths=L++w::T)
    (cut : w<(56*k+76)*4^T.length+2) :
    dTwoCheckedOrdinaryRun (k+1) p=none := by
  induction k generalizing p L T w with
  | zero =>
    have H : p.check=false := by
      cases c : p.check
      · rfl
      · simp only [DTwoArithmetic.check,Bool.and_eq_true,decide_eq_true_eq] at c
        have vec := c.2
        rw [e] at vec
        have bound := checkVectorMark L T w vec
        simp at cut
        omega
    simp [dTwoCheckedOrdinaryRun,H]
  | succ k ih =>
    cases c : p.check
    · simp [dTwoCheckedOrdinaryRun,c]
    · obtain ⟨B,hB⟩ := nextMark p L T w e
      have A : (56*(k+1)+76)*4^T.length =
          (56*k+76)*4^T.length+56*4^T.length := by
        rw [show 56*(k+1)+76=56*k+76+56 by omega,Nat.add_mul]
      rw [A] at cut
      have h : w-56*4^T.length < (56*k+76)*4^(dTwoDebitVector T).length+2 := by
        rw [debitVectorLen]
        omega
      simpa only [dTwoCheckedOrdinaryRun,c,ite_true] using
        (ih p.next B (dTwoDebitVector T) (w-56*4^T.length) hB h)

private theorem ordinaryNextScale (p : DTwoArithmetic) (d : 2≤p.tailWidths.length) :
    p.next.q=4*p.q := by
  unfold DTwoArithmetic.q DTwoArithmetic.next
  simp only [List.length_cons,debitVectorLen]
  rw [show p.tailWidths.length+1-2=(p.tailWidths.length-2)+1 by omega,Nat.pow_succ,Nat.mul_comm]

private theorem retiredFresh (p : DTwoArithmetic) (d : 2≤p.tailWidths.length) :
    ∃ w T, p.next.next.tailWidths=w::T ∧
       w=1179136*p.q+4824761-dTwoHeadCharge (4*p.q) ∧
       4^T.length=64*p.q := by
  refine ⟨p.next.head+2-dTwoHeadCharge p.next.q, dTwoDebitVector p.next.tailWidths,
    rfl, ?_, ?_⟩
  · rw [ordinaryNextScale p d]
    rfl
  · rw [debitVectorLen]
    simp only [DTwoArithmetic.next,List.length_cons,debitVectorLen]
    unfold DTwoArithmetic.q
    rw [show p.tailWidths.length+1=(p.tailWidths.length-2)+3 by omega,Nat.pow_add]
    simp [Nat.mul_comm]

/-- Every checked ordinary-only chain meets an exception by its
282nd attempted return. This does not say the machine halts there. -/
theorem dTwoOrdinaryHorizon (p : DTwoArithmetic) :
    dTwoCheckedOrdinaryRun 282 p=none := by
  cases c : p.check
  · simp [dTwoCheckedOrdinaryRun,c]
  · have d : 8≤p.tailWidths.length := by
      simp only [DTwoArithmetic.check,Bool.and_eq_true,decide_eq_true_eq] at c
      exact c.1.1
    have Q : 4096≤p.q := by
      unfold DTwoArithmetic.q
      exact Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega : 6≤p.tailWidths.length-2)
    obtain ⟨w,T,A,W,scale⟩ := retiredFresh p (by omega)
    have bound : w<(56*279+76)*4^T.length+2 := by
      rw [W,scale]
      unfold dTwoHeadCharge
      omega
    have H := markedOrdinaryLimit 279 p.next.next [] T w A bound
    show (if p.check then (if p.next.check then dTwoCheckedOrdinaryRun 280 p.next.next else none) else none)=none
    rw [c]
    simp [H]

/-- The same marked-width calculation saves one more attempted
return at the larger scales used by the late checkpoints. -/
theorem dTwoOrdinaryDeepHorizon (p : DTwoArithmetic) (Q : 16384≤p.q) :
    dTwoCheckedOrdinaryRun 281 p=none := by
  cases c : p.check
  · simp [dTwoCheckedOrdinaryRun,c]
  · have d : 8≤p.tailWidths.length := by
      simp only [DTwoArithmetic.check,Bool.and_eq_true,decide_eq_true_eq] at c
      exact c.1.1
    obtain ⟨w,T,A,W,scale⟩ := retiredFresh p (by omega)
    have bound : w<(56*278+76)*4^T.length+2 := by
      rw [W,scale]
      unfold dTwoHeadCharge
      omega
    have H := markedOrdinaryLimit 278 p.next.next [] T w A bound
    show (if p.check then (if p.next.check then dTwoCheckedOrdinaryRun 279 p.next.next else none) else none)=none
    rw [c]
    simp [H]

#print axioms dTwoOrdinaryHorizon
#print axioms dTwoOrdinaryDeepHorizon
end
