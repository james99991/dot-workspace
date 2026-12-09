import H452MarkedFullOrdinary

namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem residualScalar (n : Nat) : 146*(56*n)=2044*(n*4) := by omega

/-- At the next authenticated weak-guard failure, its first limiting
input remains in the same right-aligned depth. The actual residual
is the depth's unit scale less the fixed marked-bank debit. -/
theorem h452MarkedBankResidual146 (j : Nat) (J : 17≤j) (p r : DTwoArithmetic)
    (Len : p.tailWidths.length=j+363)
    (W : p.tailWidths[0]?=some (h452MarkedPenultWidth j))
    (Run : dTwoCheckedOrdinaryRunWeak 146 p=some r) :
    r.tailWidths.reverse[j+362]?=
      some (4^(j+363)-MarkedBankArithmetic.h452MarkedPenultFixedDebit) := by
  let i := j+362
  have I : i<p.tailWidths.length := by dsimp [i]; omega
  have R : p.tailWidths.reverse[i]?=p.tailWidths[0]? :=
    List.getElem?_reverse' (by dsimp [i]; omega)
  obtain ⟨L,Out⟩ := h452OrdinaryRetainedRunExact 146 p r Run i I
  rw [R,W,Option.getD_some] at Out
  have Power : (4:Nat)^i*4=4^(j+363) := by
    exact (Nat.pow_succ (4:Nat) i).symm
  have D := residualScalar (4^i)
  rw [Power] at D
  change h452MarkedPenultWidth j = _ at Out
  rw [show h452MarkedPenultWidth j=MarkedBankArithmetic.h452MarkedPenultWidth j by rfl,MarkedBankArithmetic.h452MarkedPenultClosed j J,D] at Out
  have B : MarkedBankArithmetic.h452MarkedPenultFixedDebit+2≤4^380 := by decide +kernel
  have S : 4^380≤(4:Nat)^(j+363) := Nat.pow_le_pow_right (by decide) (by omega)
  have OK : i<r.tailWidths.reverse.length := by simpa using L
  rw [List.getElem?_eq_getElem OK,Option.getD_some] at Out
  have Eq : r.tailWidths.reverse[i]'OK=4^(j+363)-MarkedBankArithmetic.h452MarkedPenultFixedDebit := by
    omega
  exact (List.getElem?_eq_getElem OK).trans (congrArg some Eq)

#print axioms h452MarkedBankResidual146
end BB6.H452
