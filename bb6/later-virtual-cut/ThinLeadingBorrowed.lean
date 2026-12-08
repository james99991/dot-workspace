import ThinD2Protected
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452TerminalBorrowedExact
    (j w p h y : Nat) (R S Q T : List Nat)
    (Qn : 2≤Q.length) (SN : S≠[])
    (E : clockSweep (4*(w-1)) R=p::h::S)
    (Y : h=2*y+280624361)
    (Form : R=(debitPrefix (16*4^(j+13)-2) Q)++T)
    (Bill : 4*(w-1)+(70156090+dTwoShortWithResidual 10 j*4^13)=16*4^(j+13)-76250534) :
    (2*y+1)-dTwoShortWithResidual 10 j*4^14
      =Q[1]'(by omega)-(32*4^(j+14)-305002136-2) := by
  let d := (4:Nat)^(j+13)
  let a := dTwoShortWithResidual 10 j
  have K : 1≤d := Nat.one_le_pow _ _ (by decide)
  have D : 4^(j+14)=4*d := (Nat.pow_succ 4 (j+13)).trans (Nat.mul_comm _ _)
  have B : h=R[1]'(by
    have L := congrArg List.length E
    simp only [clockSweep_length,List.length_cons] at L
    omega)-16*(w-1) := by
    have LR : 2<R.length := by
      have L := congrArg List.length E
      simp only [clockSweep_length,List.length_cons] at L
      have S0 : 0<S.length := List.length_pos_iff.mpr SN
      omega
    have H := h452ClockSweepNonlastAt (4*(w-1)) R 1 LR
    simpa only [E,List.getElem_cons_succ,List.getElem_cons_zero,Nat.pow_one] using
      (H.trans (by rw [show (4*(w-1))*4=16*(w-1) by omega]))
  have Q1 : R[1]'(by simp only [Form,List.length_append,h452DebitPrefixLen]; omega)=
      Q[1]'(by omega)-(64*d-2) := by
    simp only [Form,List.getElem_append_left (by rw [h452DebitPrefixLen]; omega :
      1<(debitPrefix (16*4^(j+13)-2) Q).length)]
    rw [h452DebitPrefixAt _ _ 1 (by omega),peelCharge_formula]
    change Q[1]'(by omega)-((16*d-2+2)*4^1-2)=_
    have P : 16*d-2+2=16*d := by omega
    rw [P,Nat.pow_one,show 16*d*4=64*d by omega]
  rw [Q1] at B
  have Sum := congrArg (fun x : Nat => 4*x) Bill
  simp only [Nat.mul_add] at Sum
  have SD : (4:Nat)*(a*4^13)=a*4^14 := by calc
    _ = a*(4^13*4) := by ac_rfl
    _ = _ := rfl
  change 4*(4*(w-1))+(4*70156090+4*(a*4^13))=4*(16*d-76250534) at Sum
  rw [SD,Nat.mul_sub_left_distrib] at Sum
  change _=Q[1]'(by omega)-(32*4^(j+14)-305002136-2)
  rw [D,show 32*(4*d)=128*d by omega]
  change 2*y+1-a*4^14=_
  have N0 : (76250534:Nat)≤16*d := Nat.le_trans (by decide : 76250534≤16*4^13) (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

#print axioms h452TerminalBorrowedExact
end BB6.H452
