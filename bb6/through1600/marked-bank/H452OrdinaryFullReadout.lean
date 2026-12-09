import H452WeakOrdinaryPrepay

namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- A checked ordinary span can be split at any internal boundary,
without rebuilding its machine-level proof. -/
theorem h452WeakOrdinarySplit (a b : Nat) (p r : DTwoArithmetic)
    (Run : dTwoCheckedOrdinaryRunWeak (a+b) p=some r) :
    ∃ q, dTwoCheckedOrdinaryRunWeak a p=some q ∧ dTwoCheckedOrdinaryRunWeak b q=some r := by
  induction a generalizing p with
  | zero =>
    exact ⟨p,rfl,by simpa only [Nat.zero_add] using Run⟩
  | succ a ih =>
    rw [show (a+1)+b=(a+b)+1 by omega] at Run
    cases C : p.checkWeak with
    | false => simp only [dTwoCheckedOrdinaryRunWeak,C,ite_false] at Run; contradiction
    | true =>
      simp only [dTwoCheckedOrdinaryRunWeak,C,ite_true] at Run
      obtain ⟨q,E,F⟩ := ih p.next Run
      exact ⟨q,by simpa only [dTwoCheckedOrdinaryRunWeak,C,ite_true] using E,F⟩

private theorem readoutDebitLength (T : List Nat) : (dTwoDebitVector T).length=T.length := by
  induction T <;> simp [dTwoDebitVector, *]

private theorem readoutTailNextLength (p : DTwoArithmetic) :
    p.next.tailWidths.length=p.tailWidths.length+1 := by
  simp only [DTwoArithmetic.next,List.length_cons,readoutDebitLength]

private theorem readoutLast (a : Nat) (T : List Nat) :
    (a::T).reverse[T.length]?.getD 0=a := by
  rw [List.reverse_cons,List.getElem?_append_right (by simp)]
  simp

/-- The original head's retired word retains its precise debit
alignment, even after an arbitrary checked ordinary span. -/
theorem h452WeakOriginalHeadReadout (k : Nat) (p r : DTwoArithmetic)
    (Run : dTwoCheckedOrdinaryRunWeak (1+k) p=some r) :
    p.tailWidths.length<r.tailWidths.length ∧
    r.tailWidths.reverse[p.tailWidths.length]?.getD 0 =
      p.head+2-dTwoHeadCharge p.q-k*(56*4^p.tailWidths.length) := by
  obtain ⟨q,X,Y⟩ := h452WeakOrdinarySplit 1 k p r Run
  have E : q=p.next := by
    cases C : p.checkWeak with
    | false => simp [dTwoCheckedOrdinaryRunWeak,C] at X
    | true =>
      simp only [dTwoCheckedOrdinaryRunWeak,C,ite_true] at X
      exact (Option.some.inj X).symm
  subst q
  have L : p.tailWidths.length<p.next.tailWidths.length := by rw [readoutTailNextLength]; omega
  obtain ⟨R,F⟩ := h452OrdinaryRetainedRunExact k p.next r Y p.tailWidths.length L
  have At : p.next.tailWidths.reverse[p.tailWidths.length]?.getD 0=p.head+2-dTwoHeadCharge p.q := by
    change ((p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector p.tailWidths).reverse[p.tailWidths.length]?.getD 0=_
    have H := readoutLast (p.head+2-dTwoHeadCharge p.q) (dTwoDebitVector p.tailWidths)
    rwa [readoutDebitLength] at H
  rw [At] at F
  exact ⟨R,by omega⟩

/-- Every newly minted and subsequently retired head can be read from
its birth index and age. No values of the original widths occur in this
formula except through the original depth and the paid-run premise. -/
theorem h452WeakMintedDepthReadout (before age : Nat) (p r : DTwoArithmetic)
    (Depth : 9≤p.tailWidths.length)
    (Run : dTwoCheckedOrdinaryRunWeak (before+(age+2)) p=some r) :
    let i := p.tailWidths.length+before+1
    let E := 512*(4^before*p.q)
    i<r.tailWidths.length ∧
      6*(r.tailWidths.reverse[i]?.getD 0)+42*age*E=11728*E+30500212 := by
  obtain ⟨q,A,B⟩ := h452WeakOrdinarySplit before (age+2) p r Run
  have L := (h452WeakOrdinaryClosedClock before p q Depth A).1
  have Q : 9≤q.tailWidths.length := by omega
  have S : q.q=4^before*p.q := by
    unfold DTwoArithmetic.q
    rw [L,show p.tailWidths.length+before-2=before+(p.tailWidths.length-2) by omega,Nat.pow_add]
  have F := h452FirstMintedExactAge age q r Q B
  simpa only [L,S] using F

/-- The new head at the end of a paid ordinary interval depends
only on the initial scale and span, not on the old head width. -/
theorem h452WeakFinalHeadReadout (k : Nat) (p r : DTwoArithmetic)
    (Depth : 9≤p.tailWidths.length)
    (Run : dTwoCheckedOrdinaryRunWeak (k+1) p=some r) :
    r.head=1179136*(4^k*p.q)+4824759 := by
  obtain ⟨q,A,B⟩ := h452WeakOrdinarySplit k 1 p r Run
  have E : r=q.next := by
    cases C : q.checkWeak with
    | false => simp [dTwoCheckedOrdinaryRunWeak,C] at B
    | true =>
      simp only [dTwoCheckedOrdinaryRunWeak,C,ite_true] at B
      exact (Option.some.inj B).symm
  have L := (h452WeakOrdinaryClosedClock k p q Depth A).1
  have S : q.q=4^k*p.q := by
    unfold DTwoArithmetic.q
    rw [L,show p.tailWidths.length+k-2=k+(p.tailWidths.length-2) by omega,Nat.pow_add]
  rw [E]
  change 1179136*q.q+4824759=_
  rw [S]

#print axioms h452WeakFinalHeadReadout
#print axioms h452WeakOrdinarySplit
#print axioms h452WeakOriginalHeadReadout
#print axioms h452WeakMintedDepthReadout
end BB6.H452
