import ThinD2Protected
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452TerminalBorrowedExactFirst
    (j w p h x : Nat) (R S Q T : List Nat)
    (Qn : 2≤Q.length) (SN : S≠[])
    (E : clockSweep (4*(w-1)) R=p::h::S)
    (Y : p=2*x+70156091)
    (Form : R=(debitPrefix (16*4^(j+13)-2) Q)++T)
    (Bill : 4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)=16*4^(j+13)-76250534) :
    (2*x+1)-dTwoShortWithResidual 10 j*4^13
      =Q[0]'(by omega)-(32*4^(j+13)-76250534-2) := by
  let d := (4:Nat)^(j+13)
  let a := dTwoShortWithResidual 10 j
  have K : 1≤d := Nat.one_le_pow _ _ (by decide)
  have B : p=R[0]'(by
    have L := congrArg List.length E
    simp only [clockSweep_length,List.length_cons] at L
    omega)-4*(w-1) := by
    have LR : 1<R.length := by
      have L := congrArg List.length E
      simp only [clockSweep_length,List.length_cons] at L
      omega
    have H := h452ClockSweepNonlastAt (4*(w-1)) R 0 LR
    simpa only [E,List.getElem_cons_zero,Nat.pow_zero,Nat.mul_one] using H
  have Q0 : R[0]'(by simp only [Form,List.length_append,h452DebitPrefixLen]; omega)=
      Q[0]'(by omega)-(16*d-2) := by
    simp only [Form,List.getElem_append_left (by rw [h452DebitPrefixLen]; omega :
      0<(debitPrefix (16*4^(j+13)-2) Q).length)]
    rw [h452DebitPrefixAt _ _ 0 (by omega)]
    rfl
  rw [Q0] at B
  change 2*x+1-a*4^13=Q[0]'(by omega)-(32*d-76250534-2)
  change 4*(w-1)+(70156090+a*4^13)=16*d-76250534 at Bill
  have N0 : (76250534:Nat)≤16*d := Nat.le_trans (by decide : 76250534≤16*4^13)
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

#print axioms h452TerminalBorrowedExactFirst
end BB6.H452
