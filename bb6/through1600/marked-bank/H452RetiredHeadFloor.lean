import H452ExactBankAfterOrdinary

namespace BB6.H452
set_option maxHeartbeats 0

/-- The original head of this paid span is another old rail after the
first return. Its lower representative is preserved by later debits. -/
theorem h452RetiredHeadLowerEven (k : Nat) (p r : DTwoArithmetic)
    (Run : dTwoCheckedOrdinaryRunWeak (1+(k+1)) p=some r)
    (lower : Nat)
    (Floor : lower≤p.head+2-dTwoHeadCharge p.q-(k+1)*(56*4^p.tailWidths.length))
    (Even : lower%2=0) :
    ∃ delta, delta%2=0 ∧ r.tailWidths.reverse[p.tailWidths.length]?.getD 0=lower+delta := by
  obtain ⟨mid,A,B⟩ := h452WeakOrdinarySplit 1 (k+1) p r Run
  have E : mid=p.next := by
    cases C : p.checkWeak with
    | false => simp [dTwoCheckedOrdinaryRunWeak,C] at A
    | true =>
      simp only [dTwoCheckedOrdinaryRunWeak,C,ite_true] at A
      exact (Option.some.inj A).symm
  have L (T : List Nat) : (dTwoDebitVector T).length=T.length := by
    induction T <;> simp [dTwoDebitVector, *]
  have Mid : p.tailWidths.length<mid.tailWidths.length := by
    rw [E]
    change p.tailWidths.length<((p.head+2-dTwoHeadCharge p.q)::dTwoDebitVector p.tailWidths).length
    simp [L]
  have Out := (h452WeakOriginalHeadReadout (k+1) p r Run).2
  rw [←Out] at Floor
  exact h452WeakRetainedEvenSurplus k mid r B _ lower Mid Even Floor

#print axioms h452RetiredHeadLowerEven
end BB6.H452
