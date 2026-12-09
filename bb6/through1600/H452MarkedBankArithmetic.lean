import Lean
namespace BB6.H452.MarkedBankArithmetic
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0

def h452UpperEDebt : Nat :=
  4*4^366+3660025632*4^352+2340267520*4^350+44531702

def h452FirstALongJ : Nat := (39040273408*4^349-11132974)/6

def h452GapMExact (j : Nat) : Nat :=
  let N := 1024*4^(j+360)
  (1024*N-h452UpperEDebt)-4*(224*N-1577056)-16*h452FirstALongJ-168

def h452MarkedPenultWidth (j : Nat) : Nat :=
  h452GapMExact j-41-3074958752*4^346+1-(192*4^(j-1)-4)*4^361

def h452MarkedPenultFixedDebit : Nat :=
  h452UpperEDebt+16*h452FirstALongJ+3074958752*4^346-4^362-6308016

/-- Exact right-aligned depth j+363, counting the final W2 at zero. -/
theorem h452MarkedPenultClosed (j : Nat) (J : 17≤j) :
    h452MarkedPenultWidth j=2045*4^(j+363)-h452MarkedPenultFixedDebit := by
  let Q : Nat := 4^(j+360)
  have Small : 4^377≤Q := Nat.pow_le_pow_right (by decide) (by omega)
  have Fixed : h452UpperEDebt+16*h452FirstALongJ+3074958752*4^346+4^362+1577056≤4^377 := by decide +kernel
  have Positive : 4^362+6308016≤h452UpperEDebt+16*h452FirstALongJ+3074958752*4^346 := by decide +kernel
  have P : (4:Nat)^(j-1)*4^361=Q := by
    rw [←Nat.pow_add,show j-1+361=j+360 by omega]; rfl
  have D : (4:Nat)^(j+363)=64*Q := by
    rw [show j+363=(j+360)+3 by omega,Nat.pow_add,show (4:Nat)^3=64 by decide,Nat.mul_comm]
  have C : (192*4^(j-1)-4)*4^361=192*Q-4^362 := by
    rw [Nat.sub_mul,Nat.mul_assoc,P,show (4:Nat)*4^361=4^362 by decide +kernel]
  rw [h452MarkedPenultWidth,C,D,h452GapMExact,h452MarkedPenultFixedDebit]
  change ((1024*(1024*Q)-h452UpperEDebt)-4*(224*(1024*Q)-1577056)-16*h452FirstALongJ-168)
      -41-3074958752*4^346+1-(192*Q-4^362)=
      2045*(64*Q)-(h452UpperEDebt+16*h452FirstALongJ+3074958752*4^346-4^362-6308016)
  omega

/-- This particular inherited width pays 146 weak ordinary charges
but not 147, irrespective of how much other widths can pay. -/
theorem h452MarkedPenultChargeExact (j : Nat) (J : 17≤j) :
    14*146*4^(j+363)+2≤h452MarkedPenultWidth j ∧
      h452MarkedPenultWidth j<14*147*4^(j+363)+2 := by
  rw [h452MarkedPenultClosed j J]
  have P : h452MarkedPenultFixedDebit+2≤4^380 := by decide +kernel
  have Q : 4^380≤(4:Nat)^(j+363) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

#print axioms h452MarkedPenultClosed
#print axioms h452MarkedPenultChargeExact
end BB6.H452.MarkedBankArithmetic
