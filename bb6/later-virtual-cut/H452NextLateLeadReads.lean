import ThinLeadArithmetic
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- All twelve startup words which later rotate back to the exposed
right prefix, not merely the two words sent into the protected wire. -/
theorem h452LateStartupLeadRead (a b p q r s u : Nat) (U R : List Nat)
    (LU : 366≤U.length) (LR : R.length=364)
    (E : (h452NormalizeStripResult a b ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=
      (2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R)
    (i : Nat) (I : i<12) (P : 1≤U[361-i]'(by omega)) :
    ((2*s+7)::(2*u+7)::clockSweep 512 R)[i]?.getD 0=2*U[361-i]'(by omega)+3-64*4^i := by
  let V := (2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R
  have LV : V.length=368 := by simp [V,LR]
  have H := h452StripLeadRightAffine a b p U V LU LV E (i+2) (by omega)
    (by simpa only [show 363-(i+2)=361-i by omega] using P)
  simp only [show 363-(i+2)=361-i by omega] at H
  cases i with
  | zero =>
    change 2*s+39=2*U[361]'(by omega)+3-32 at H
    change 2*s+7=2*U[361]'(by omega)+3-64
    omega
  | succ i =>
    cases i with
    | zero =>
      change 2*u+135=2*U[360]'(by omega)+3-128 at H
      change 2*u+7=2*U[360]'(by omega)+3-256
      omega
    | succ i =>
      change R[i]'(by omega)=2*U[361-(i+2)]'(by omega)+3-2*4^(i+4) at H
      have K : (2:Nat)*4^(i+4)=512*4^i := by
        rw [Nat.pow_add,Nat.mul_comm (4^i),←Nat.mul_assoc]
      have K' : (64:Nat)*4^(i+2)=1024*4^i := by
        rw [Nat.pow_add,Nat.mul_comm (4^i),←Nat.mul_assoc]
      change (clockSweep 512 R)[i]?.getD 0=2*U[361-(i+2)]'(by omega)+3-64*4^(i+2)
      rw [List.getElem?_eq_getElem (by rw [clockSweep_length]; omega),Option.getD_some,
        h452ClockSweepNonlastAt _ _ _ (by omega),H,K,K',Nat.sub_sub]
      omega

/-- Exact budget on a moved width at exposed right position i+3.
The fixed strip debit cancels the fixed portion of the later bill. -/
theorem h452LateStartupLeadFunds (j i slot wire v : Nat) (_J : 1≤j)
    (Read : wire=2*slot+3-64*4^i)
    (Rotate : 2*v+1=wire-192*4^i)
    (Q : 6144*4^(j-1+i)≤slot+1) :
    (192*4^(j-1)-4)*4^(i+3)+2≤2*v+2 := by
  have Bill : (192*4^(j-1)-4)*4^(i+3)=12288*4^(j-1+i)-256*4^i := by
    rw [Nat.sub_mul,show (4:Nat)^(i+3)=4^i*64 by rw [Nat.pow_add]]
    have E : 192*4^(j-1)*(4^i*64)=12288*4^(j-1+i) := by
      rw [Nat.pow_add]
      show (192:Nat)*4^(j-1)*(4^i*64)=(192*64)*(4^(j-1)*4^i)
      ac_rfl
    rw [E,show 4*(4^i*64)=256*4^i by
      calc
        _ = (4*64)*4^i := by ac_rfl
        _ = _ := rfl]
  rw [Bill]
  omega

#print axioms h452LateStartupLeadRead
#print axioms h452LateStartupLeadFunds
end BB6.H452
