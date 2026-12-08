import MixedD2ToPreDonorUniform
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452TerminalRetainsBorrowed (p a : Nat) (ps P R cS : List Nat)
    (C : cS=clockSweep 10 (agedShortChainResult p ps (P++a::R)).2.1) :
    cS.drop (ps.length+P.length)=
      clockSweep (dTwoShortWithResidual 10 ps.length*4^P.length) (a::R) := by
  let Q := P++a::R
  let V := (agedShortChainResult p ps Q).2.1
  have NQ : Q≠[] := by simp [Q]
  have E : V.drop ps.length=clockSweep (agedShortReserve ps.length) Q :=
    dTwoAgedShortChainTail p ps Q NQ
  have NV : V.drop ps.length≠[] := by
    rw [E]
    intro Z
    have LF := clockSweep_length (agedShortReserve ps.length) Q
    rw [Z] at LF
    exact NQ (List.length_eq_zero_iff.mp LF.symm)
  change cS.drop (ps.length+P.length)=_
  rw [C,←List.drop_drop,dTwoFloorSweepDrop 10 ps.length V NV,E,clockSweep_add,
    Nat.mul_comm 10 (4^ps.length),←dTwoShortWithResidualClosed]
  have X : Q.drop P.length=a::R := by simp [Q]
  rw [dTwoFloorSweepDrop _ _ _ (by simp [X]),X]

theorem h452TerminalBorrowedLower (j w p h y : Nat) (R S : List Nat)
    (N : S≠[])
    (E : clockSweep (4*(w-1)) R=p::h::S)
    (B : ClockBudget
      (4*(w-1)+(70156090+dTwoShortWithResidual 42 j*4^13)+33554432) R)
    (Y : h=2*y+280624361) :
    32*4^(j+14)+134217728+1≤
      (2*y+1)-dTwoShortWithResidual 10 j*4^14 := by
  let k := 70156090+dTwoShortWithResidual 42 j*4^13+33554432
  have K : ClockBudget (4*(w-1)+k) R := by
    have M : 4*(w-1)+k=4*(w-1)+(70156090+dTwoShortWithResidual 42 j*4^13)+33554432 := by
      dsimp only [k]
      omega
    rwa [M]
  have R0 := clockBudgetSweep (4*(w-1)) k R (by omega) K
  rw [E] at R0
  have Budget : 4*k+1≤h := by
    cases S with
    | nil => exact (N rfl).elim
    | cons h S => exact R0.2.2.2.1
  have D42 := dTwoShortWithResidualClosed 42 j
  have D10 := dTwoShortWithResidualClosed 10 j
  have D : dTwoShortWithResidual 42 j=dTwoShortWithResidual 10 j+32*4^j := by omega
  have E1 : (4:Nat)*4^13=4^14 := by decide
  dsimp only [k] at Budget
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm 4 (dTwoShortWithResidual 42 j),E1] at Budget
  have EE : dTwoShortWithResidual 42 j*4^14=
      dTwoShortWithResidual 10 j*4^14+32*4^(j+14) := by
    rw [D,Nat.add_mul,Nat.mul_assoc,←Nat.pow_add]
  rw [EE,Y] at Budget
  omega

#print axioms h452TerminalRetainsBorrowed
#print axioms h452TerminalBorrowedLower
end BB6.H452
