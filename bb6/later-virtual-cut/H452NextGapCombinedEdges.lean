import H452NextGapCombined
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
private theorem h452GapDebitBound (i d Q c e : Nat)
    (L : 4^(i+d)≤Q) (C : 3074958752+e≤c*4^d) :
    3074958752*4^i+e≤c*Q := by
  have P : 1≤(4:Nat)^i := Nat.one_le_pow _ _ (by decide)
  have PE := Nat.mul_le_mul_left e P
  have T := Nat.mul_le_mul_right ((4:Nat)^i) C
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (4^d),←Nat.pow_add] at T
  have Z := Nat.mul_le_mul_left c L
  omega

theorem h452CombinedLateDonor (j y : Nat)
    (J : 17≤j) (Y : 16*4^(j+360)≤y) :
    h452CombinedGapBill j 344 ≤ 2*y-16*4^(j+360)+1 := by
  have H := h452CombinedGapBillLE j 344 (by omega)
  have E : 192*4^(j+14+344)=12*4^(j+360) := by
    have X : (4:Nat)^(j+360)=4^(j+14+344)*16 :=
      calc
        (4:Nat)^(j+360) = 4^((j+14+344)+2) :=
          congrArg (fun n : Nat => (4:Nat)^n) (by omega)
        _ = _ := Nat.pow_add (4:Nat) (j+14+344) 2
    calc
      _ = (12*16)*4^(j+14+344) := rfl
      _ = 12*(4^(j+14+344)*16) := (show ∀ T : Nat, (12*16)*T=12*(T*16) by intro T; omega) _
      _ = _ := congrArg (12*·) X.symm
  rw [E] at H
  have L : (4:Nat)^377≤4^(j+360) := Nat.pow_le_pow_right (by decide) (by omega)
  have P := h452GapDebitBound 344 33 (4^(j+360)) 4 0 L (by decide +kernel)
  simp only [Nat.add_zero] at P
  generalize 4^344=X at H P
  omega

theorem h452CombinedFinalPayers (j K M w J : Nat)
    (JJ : 17≤j)
    (B : 1045*(1024*4^(j+360))/8≤3*w+775823)
    (Kbal : 3*K+521*(1024*4^(j+360))/4=3*w+2*J+775833)
    (MB : 102*(1024*4^(j+360))-168≤M) :
    h452CombinedGapBill j 345≤K-5 ∧ h452CombinedGapBill j 346≤M-41 := by
  let Q : Nat := 4^(j+360)
  have L : (4:Nat)^377≤Q := Nat.pow_le_pow_right (by decide) (by omega)
  change 1045*(1024*Q)/8≤3*w+775823 at B
  change 3*K+521*(1024*Q)/4=3*w+2*J+775833 at Kbal
  change 102*(1024*Q)-168≤M at MB
  have H := h452CombinedGapBillLE j 345 (by omega)
  have I := h452CombinedGapBillLE j 346 (by omega)
  have E : 192*4^(j+14+345)=48*Q := by
    have X : Q=4^(j+14+345)*4 :=
      calc
        Q = 4^((j+14+345)+1) := congrArg (fun n : Nat => (4:Nat)^n) (by omega)
        _ = _ := Nat.pow_succ (4:Nat) (j+14+345)
    calc
      _ = (48*4)*4^(j+14+345) := rfl
      _ = 48*(4^(j+14+345)*4) := (show ∀ T : Nat, (48*4)*T=48*(T*4) by intro T; omega) _
      _ = _ := congrArg (48*·) X.symm
  rw [E] at H
  change h452CombinedGapBill j 346≤3074958752*4^346+192*Q+1 at I
  have K0 := h452GapDebitBound 345 32 Q 16 6 L (by decide +kernel)
  have M0 := h452GapDebitBound 346 31 Q 1 210 L (by decide +kernel)
  simp only [Nat.one_mul] at M0
  generalize 4^345=X at H K0
  generalize 4^346=Y at I M0
  exact ⟨by omega,by omega⟩

#print axioms h452CombinedGapBillLE
#print axioms h452CombinedRawPayer
#print axioms h452CombinedYFromPhysical
#print axioms h452CombinedLateDonor
#print axioms h452CombinedFinalPayers
end BB6.H452
