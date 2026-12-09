import OrdinaryWeakRun
namespace BB6.H452
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

private theorem debitLength (T : List Nat) : (dTwoDebitVector T).length=T.length := by
  induction T with
  | nil => rfl
  | cons _ _ ih => simp only [dTwoDebitVector,List.length_cons,ih]

private theorem debitAt (T : List Nat) (i : Nat) (I : i<T.length) :
    (dTwoDebitVector T)[i]'(by rwa [debitLength])=
      T[i]'I-56*4^(T.length-1-i) := by
  induction T generalizing i with
  | nil => simp at I
  | cons w T ih =>
    cases i with
    | zero => simp only [dTwoDebitVector,List.getElem_cons_zero,List.length_cons,Nat.add_sub_cancel,Nat.sub_zero]
    | succ i =>
      have A : i<T.length := by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using I
      have K := ih i A
      simpa only [dTwoDebitVector,List.getElem_cons_succ,List.length_cons,Nat.add_sub_cancel,
        show T.length-(i+1)=T.length-1-i by omega] using K

/-- In the physical tail vector, starting at its rightmost entry
    of physical depth one, the old word at coordinate i pays a
    debit of 56*4^i, and the newly retired head is not that word. -/
theorem h452OrdinaryRetainedStep (p : DTwoArithmetic) (i : Nat)
    (I : i<p.tailWidths.length) :
    p.next.tailWidths.reverse[i]?.getD 0=
      p.tailWidths.reverse[i]?.getD 0-56*4^i := by
  let T := p.tailWidths
  change i<T.length at I
  have LR : i<T.reverse.length := by rwa [List.length_reverse]
  have LD : i<(dTwoDebitVector T).reverse.length := by rwa [List.length_reverse,debitLength]
  have J : T.length-1-i<T.length := by omega
  change (((p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector T).reverse)[i]?.getD 0=
    T.reverse[i]?.getD 0-56*4^i
  rw [List.reverse_cons,List.getElem?_append_left LD,List.getElem?_eq_getElem LD,
    List.getElem?_eq_getElem LR,Option.getD_some,Option.getD_some,List.getElem_reverse,List.getElem_reverse]
  simp only [debitLength]
  rw [debitAt _ _ J,show T.length-1-(T.length-1-i)=i by omega]

/-- Compose any verified weak ordinary span at a fixed retained depth.
    The input/output pair need not be concretely enumerated in the
    statement. This covers the ordinary pieces of the fitted circuit. -/
theorem h452OrdinaryRetainedRun (n : Nat) (p r : DTwoArithmetic)
    (Cert : dTwoCheckedOrdinaryRunWeak n p=some r)
    (i : Nat) (I : i<p.tailWidths.length) :
    i<r.tailWidths.length ∧ r.tailWidths.reverse[i]?.getD 0=
      p.tailWidths.reverse[i]?.getD 0-n*(56*4^i) := by
  induction n generalizing p with
  | zero =>
    have E : p=r := Option.some.inj Cert
    subst r
    simp [I]
  | succ n ih =>
    cases C : p.checkWeak with
    | false => simp [dTwoCheckedOrdinaryRunWeak,C] at Cert
    | true =>
      simp only [dTwoCheckedOrdinaryRunWeak,C,if_pos rfl] at Cert
      have K : i<p.next.tailWidths.length := by
        change i<((p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector p.tailWidths).length
        simp only [List.length_cons,debitLength]
        omega
      obtain ⟨L,Eq⟩ := ih p.next Cert K
      refine ⟨L,?_⟩
      have Sum : 56*4^i+n*(56*4^i)=(n+1)*(56*4^i) := by
        rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
      rw [Eq,h452OrdinaryRetainedStep p i I,Nat.sub_sub,Sum]
      
private theorem guardAt (T : List Nat) (G : dTwoVectorGuardWeak T) (i : Nat)
    (I : i<T.length) :
    56*4^(T.length-1-i)+2≤T[i]'I := by
  induction T generalizing i with
  | nil => simp at I
  | cons w T ih =>
    cases i with
    | zero =>
      simpa only [List.length_cons,Nat.add_sub_cancel,Nat.sub_zero,List.getElem_cons_zero] using G.1.1
    | succ i =>
      have A : i<T.length := by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using I
      have K := ih G.2 i A
      simpa only [List.getElem_cons_succ,List.length_cons,Nat.add_sub_cancel,
        show T.length-(i+1)=T.length-1-i by omega] using K

private theorem guardReverse (p : DTwoArithmetic) (C : p.checkWeak=true) (i : Nat)
    (I : i<p.tailWidths.length) :
    56*4^i+2≤p.tailWidths.reverse[i]?.getD 0 := by
  simp only [DTwoArithmetic.checkWeak,Bool.and_eq_true,decide_eq_true_eq] at C
  have K : i<p.tailWidths.reverse.length := by rwa [List.length_reverse]
  have J : p.tailWidths.length-1-i<p.tailWidths.length := by omega
  rw [List.getElem?_eq_getElem K,Option.getD_some,List.getElem_reverse]
  have G := guardAt _ (dTwoCheckVectorWeakSoundWeak _ C.2) (p.tailWidths.length-1-i) J
  simpa only [show p.tailWidths.length-1-(p.tailWidths.length-1-i)=i by omega] using G

/-- On a proved ordinary interval there is genuine addition of the
    very same debit, not merely a saturated subtraction identity. -/
theorem h452OrdinaryRetainedRunExact (n : Nat) (p r : DTwoArithmetic)
    (Cert : dTwoCheckedOrdinaryRunWeak n p=some r)
    (i : Nat) (I : i<p.tailWidths.length) :
    i<r.tailWidths.length ∧ p.tailWidths.reverse[i]?.getD 0=
      r.tailWidths.reverse[i]?.getD 0+n*(56*4^i) := by
  induction n generalizing p with
  | zero =>
    have E : p=r := Option.some.inj Cert
    subst r
    simp [I]
  | succ n ih =>
    cases C : p.checkWeak with
    | false => simp [dTwoCheckedOrdinaryRunWeak,C] at Cert
    | true =>
      simp only [dTwoCheckedOrdinaryRunWeak,C,ite_true] at Cert
      have K : i<p.next.tailWidths.length := by
        change i<((p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector p.tailWidths).length
        simp only [List.length_cons,debitLength]
        omega
      obtain ⟨L,Eq⟩ := ih p.next Cert K
      have S := h452OrdinaryRetainedStep p i I
      have P := guardReverse p C i I
      have E : (n+1)*(56*4^i)=n*(56*4^i)+56*4^i := by rw [Nat.add_mul,Nat.one_mul]
      rw [E]
      exact ⟨L,by omega⟩

/-- Interface with the checked exceptional-return debit ledger.
    Right index one is the word immediately before the final W2. -/
theorem h452OrdinarySuffixSpent (n : Nat) (p r : DTwoArithmetic)
    (Cert : dTwoCheckedOrdinaryRunWeak n p=some r) :
    DTwoSuffixSpent (14*n) p.tailWidths.length
      ((p.head::p.tailWidths)++[2]) ((r.head::r.tailWidths)++[2]) := by
  intro d D M
  let i := d-1
  have I : i<p.tailWidths.length := by dsimp [i]; omega
  obtain ⟨L,E⟩ := h452OrdinaryRetainedRunExact n p r Cert i I
  have PRead (x : DTwoArithmetic) (K : i<x.tailWidths.length) :
      ((x.head::x.tailWidths)++[2]).reverse[d]? = x.tailWidths.reverse[i]? := by
    have H : i<x.tailWidths.reverse.length := by rwa [List.length_reverse]
    rw [List.reverse_append,List.reverse_cons,List.reverse_cons,List.reverse_nil,List.nil_append]
    change ([2]++(x.tailWidths.reverse++[x.head]))[d]?=_
    rw [List.singleton_append,show d=i+1 by dsimp [i]; omega,List.getElem?_cons_succ,List.getElem?_append_left H]
  have P0 : i<p.tailWidths.reverse.length := by rwa [List.length_reverse]
  have R0 : i<r.tailWidths.reverse.length := by rwa [List.length_reverse]
  rw [List.getElem?_eq_getElem P0,List.getElem?_eq_getElem R0,Option.getD_some,Option.getD_some] at E
  refine ⟨_,_,(PRead p I).trans (List.getElem?_eq_getElem P0),(PRead r L).trans (List.getElem?_eq_getElem R0),?_⟩
  have K : (14*n)*4^(d+1)=4*(n*(56*4^i)) := by
    have H : (4:Nat)^(d+1)=4^i*16 := by
      rw [show d+1=i+2 by dsimp [i]; omega,Nat.pow_add]
    rw [H]
    calc
      _ = (14*16)*(n*4^i) := by ac_rfl
      _ = _ := by
        rw [show (14:Nat)*16=4*56 by decide]
        ac_rfl
  rw [K,E,Nat.mul_add]

#print axioms h452OrdinaryRetainedStep
#print axioms h452OrdinaryRetainedRun
#print axioms h452OrdinaryRetainedRunExact
#print axioms h452OrdinarySuffixSpent
end BB6.H452
