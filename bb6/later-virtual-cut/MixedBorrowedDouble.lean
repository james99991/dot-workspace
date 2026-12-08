import MixedBorrowedStrip
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452TerminalBorrowedLowerDouble (j w p h y : Nat) (R S : List Nat)
    (N : S≠[])
    (E : clockSweep (4*(w-1)) R=p::h::S)
    (B : ClockBudget
      (4*(w-1)+(70156090+dTwoShortWithResidual 42 j*4^13)+67108864) R)
    (Y : h=2*y+280624361) :
    32*4^(j+14)+268435456+1≤
      (2*y+1)-dTwoShortWithResidual 10 j*4^14 := by
  let k := 70156090+dTwoShortWithResidual 42 j*4^13+67108864
  have K : ClockBudget (4*(w-1)+k) R := by
    have M : 4*(w-1)+k=4*(w-1)+(70156090+dTwoShortWithResidual 42 j*4^13)+67108864 := by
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

#print axioms h452TerminalBorrowedLowerDouble
end BB6.H452
