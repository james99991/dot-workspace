import H452NextUpperSweep
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452GapFinalPayers (j K M w J : Nat)
    (JJ : 17≤j)
    (B : 1045*(1024*4^(j+360))/8≤3*w+775823)
    (Kbal : 3*K+521*(1024*4^(j+360))/4=3*w+2*J+775833)
    (MB : 102*(1024*4^(j+360))-168≤M) :
    3074958752*4^345+1≤K-5 ∧ 3074958752*4^346+1≤M-41 := by
  let Q : Nat := 4^(j+360)
  have L : (4:Nat)^377≤Q := Nat.pow_le_pow_right (by decide) (by omega)
  change 1045*(1024*Q)/8≤3*w+775823 at B
  change 3*K+521*(1024*Q)/4=3*w+2*J+775833 at Kbal
  change 102*(1024*Q)-168≤M at MB
  have K0 : (3:Nat)*(3074958752*4^345+6)≤384*4^377 := by decide +kernel
  have M0 : (3074958752:Nat)*4^346+210≤104448*4^377 := by decide +kernel
  omega

/-- If the post-sweep short donor is the expected stored width
2*y−16Q+1, the stronger y bound here pays its whole gap debit. -/
theorem h452GapLateDonor (j y : Nat)
    (JJ : 17≤j) (YY : 9*4^(j+360)≤y) :
    3074958752*4^344+1≤2*y-16*4^(j+360)+1 := by
  have L : (4:Nat)^377≤4^(j+360) := Nat.pow_le_pow_right (by decide) (by omega)
  have P : (3074958752:Nat)*4^344≤2*4^377 := by decide +kernel
  omega

#print axioms h452GapFinalPayers
#print axioms h452GapLateDonor
end BB6.H452
