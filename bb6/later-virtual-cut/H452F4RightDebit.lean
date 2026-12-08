import H452QuarterPhysical
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

/-- All three payments on the seven-word older tail before F4. The
constant 108 is the retained credit from the marked exit. -/
theorem h452F4OlderTailDebit :
    (2340267456:Nat)*4^345+256*(4^344-1)+148 =
      2340267520*4^345-108 := by decide +kernel

theorem h452F4OlderTailSweep (A : List Nat) (i : Nat)
    (I : i+1<A.length) :
    let R := clockSweep 148 (clockSweep (256*(4^344-1)) (clockSweep (2340267456*4^345) A))
    R[i]?.getD 0 = A[i]'(by omega)-(2340267520*4^(345+i)-108*4^i) := by
  intro R
  have Eq : R=clockSweep (2340267520*4^345-108) A := by
    dsimp only [R]
    rw [clockSweep_add,clockSweep_add]
  rw [Eq,List.getElem?_eq_getElem (by rw [clockSweep_length]; omega),Option.getD_some,
    h452ClockSweepNonlastAt _ _ _ I,Nat.sub_mul,Nat.mul_assoc,←Nat.pow_add]

theorem h452F4OlderTailOverage (A : List Nat) (i extra : Nat)
    (I : i+1<A.length) (E : A[i]'(by omega)=2340267520*4^(345+i)+extra) :
    let R := clockSweep 148 (clockSweep (256*(4^344-1)) (clockSweep (2340267456*4^345) A))
    R[i]?.getD 0=extra+108*4^i := by
  intro R
  have P := h452F4OlderTailSweep A i I
  change R[i]?.getD 0=_ at P
  rw [P,E]
  have F : (108:Nat)*4^i≤2340267520*4^(345+i) := by
    rw [Nat.pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)
  omega

theorem h452F4FourthRightFromOldestControl (A : List Nat)
    (I : 4<A.length) (E : A[3]'(by omega)=2340267520*4^348+2783243) :
    let R := clockSweep 148 (clockSweep (256*(4^344-1)) (clockSweep (2340267456*4^345) A))
    R[3]?.getD 0=2790155 := by
  intro R
  have P := h452F4OlderTailOverage A 3 2783243 I (by simpa using E)
  exact P

#print axioms h452F4OlderTailSweep
#print axioms h452F4FourthRightFromOldestControl
end BB6.H452
