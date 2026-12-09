import H452OrdinaryFullReadout

namespace BB6.H452

/-- An inherited width's symbolic offset is carried unchanged by a
paid ordinary span. The lower representative must afford the debit;
without this premise subtraction on natural numbers is not affine. -/
theorem h452WeakRetainedOffsetReadout (n : Nat) (p r : DTwoArithmetic)
    (Run : dTwoCheckedOrdinaryRunWeak n p = some r)
    (i lower offset : Nat) (I : i < p.tailWidths.length)
    (Input : p.tailWidths.reverse[i]?.getD 0 = lower + offset)
    (Floor : n * (56 * 4^i) ≤ lower) :
    i < r.tailWidths.length ∧
    r.tailWidths.reverse[i]?.getD 0 = (lower - n * (56 * 4^i)) + offset := by
  obtain ⟨L,Out⟩ := h452OrdinaryRetainedRunExact n p r Run i I
  rw [Input] at Out
  exact ⟨L,by omega⟩

/-- The initial head becomes another inherited rail. A lower
representative that pays retirement and the later ordinary debits
preserves the head's original offset on that rail. -/
theorem h452WeakOriginalHeadOffsetReadout (k : Nat) (p r : DTwoArithmetic)
    (Run : dTwoCheckedOrdinaryRunWeak (1+k) p = some r)
    (lower offset : Nat) (Input : p.head = lower + offset)
    (Floor : dTwoHeadCharge p.q + k * (56 * 4^p.tailWidths.length) ≤ lower + 2) :
    p.tailWidths.length < r.tailWidths.length ∧
    r.tailWidths.reverse[p.tailWidths.length]?.getD 0 =
      (lower + 2 - (dTwoHeadCharge p.q + k * (56 * 4^p.tailWidths.length))) + offset := by
  obtain ⟨L,Out⟩ := h452WeakOriginalHeadReadout k p r Run
  rw [Input] at Out
  exact ⟨L,by omega⟩


private theorem h452WidthVectorParity (T : List Nat)
    (Guard : dTwoVectorGuardWeak T) : ∀ w ∈ T, w % 2 = 0 := by
  induction T with
  | nil => simp
  | cons v T ih =>
    intro w M
    rcases List.mem_cons.mp M with rfl | M
    · exact Guard.1.2
    · exact ih Guard.2 w M

/-- After a nonempty paid span, every old rail admits a nonnegative
even surplus over any chosen even lower bound. This derives the
parity needed by the symbolic replay from the actual guard. -/
theorem h452WeakRetainedEvenSurplus (n : Nat) (p r : DTwoArithmetic)
    (Run : dTwoCheckedOrdinaryRunWeak (n+1) p = some r)
    (i floor : Nat) (I : i < p.tailWidths.length)
    (Even : floor % 2 = 0)
    (Bound : floor ≤ r.tailWidths.reverse[i]?.getD 0) :
    ∃ offset : Nat, offset % 2 = 0 ∧ r.tailWidths.reverse[i]?.getD 0 = floor + offset := by
  have C : p.checkWeak = true := by
    cases E : p.checkWeak
    · simp [dTwoCheckedOrdinaryRunWeak,E] at Run
    · rfl
  simp only [DTwoArithmetic.checkWeak,Bool.and_eq_true,decide_eq_true_eq] at C
  have G := h452WidthVectorParity _ (dTwoCheckVectorWeakSoundWeak _ C.2)
  have J : i < p.tailWidths.reverse.length := by simpa only [List.length_reverse] using I
  have P : p.tailWidths.reverse[i]?.getD 0 % 2 = 0 := by
    rw [List.getElem?_eq_getElem J,Option.getD_some]
    exact G _ (List.mem_reverse.mp (List.getElem_mem _))
  obtain ⟨_,E⟩ := h452OrdinaryRetainedRunExact (n+1) p r Run i I
  have D : ((n+1)*(56*4^i))%2=0 := by
    have X : (56*4^i)%2=0 := by omega
    rw [Nat.mul_mod, X, Nat.mul_zero]
  exact ⟨r.tailWidths.reverse[i]?.getD 0-floor,by omega,by omega⟩

#print axioms h452WeakRetainedEvenSurplus
#print axioms h452WeakRetainedOffsetReadout
#print axioms h452WeakOriginalHeadOffsetReadout
end BB6.H452
