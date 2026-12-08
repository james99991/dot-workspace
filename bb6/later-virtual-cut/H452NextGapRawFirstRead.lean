import ThinCalibratedAffine
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452GapRawFirstRead (j r : Nat) (Q cS T : List Nat)
    (LQ : Q.length=352) (LT : T≠[])
    (Anc : cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
      ((debitPrefix (16*4^(j+13)-2) Q)++T)).drop 2)
    (I : 3≤r) (J : r≤346)
    (Lower : 64*4^(j+13+r)+7≤Q[r]'(by omega)) :
    let i := j+13+r
    let x := cS[i]?.getD 0
    32*4^i+1≤x ∧ x-28*4^i=Q[r]'(by omega)-60*4^i+76250534*4^r+2 := by
  intro i x
  have E := h452CalibratedRailFromDeposit j Q cS T LQ LT Anc r (by omega) (by omega)
  change (cS.drop i).head?.getD 0=_ at E
  rw [List.head?_drop,Nat.sub_mul,Nat.mul_assoc,←Nat.pow_add] at E
  change x=Q[r]'(by omega)-(32*4^i-76250534*4^r-2) at E
  have H0 : (76250534:Nat)*4^r+2≤32*4^i := by
    have H : (76250534:Nat)+2≤32*4^(j+13) :=
      Nat.le_trans (by decide : 76250536≤32*4^13)
        (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide) (by omega)))
    have T0 := Nat.mul_le_mul_right ((4:Nat)^r) H
    rw [Nat.add_mul,Nat.mul_assoc,←Nat.pow_add] at T0
    have P : 1≤(4:Nat)^r := Nat.one_le_pow _ _ (by decide)
    exact (by omega : 76250534*4^r+2≤32*4^(j+13+r))
  change 64*4^i+7≤Q[r]'(by omega) at Lower
  omega

#print axioms h452GapRawFirstRead
end BB6.H452
