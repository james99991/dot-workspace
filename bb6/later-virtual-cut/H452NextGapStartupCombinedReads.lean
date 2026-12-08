import H452NextGapLaunch
import H452NextGapFirstCombined
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
theorem h452GapStartupTwoReads (a b p x y z u s t : Nat) (U R : List Nat)
    (LU : 366≤U.length) (Len : R.length=364)
    (Full : (h452NormalizeStripResult a b ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=x::y::z::u::R)
    (k : Nat) (K : k=14 ∨ k=15) (P : 1≤U[363-k]'(by omega)) :
    let V := (2*s+7)::(2*t+7)::clockSweep 512 R
    V[k-2]?.getD 0=2*U[363-k]'(by omega)+3-4*4^k := by
  intro V
  have E : k=k-4+1+1+1+1 := by omega
  have H := h452StripLeadRightAffine a b p U (x::y::z::u::R) LU (by simp [Len]) Full k (by omega) P
  have S : k-2<V.length := by simp [V,clockSweep_length,Len]; omega
  have H0 : (x::y::z::u::R)[k]'(by simp [Len]; omega)=R[k-4]'(by omega) := by
    rcases K with rfl | rfl <;> rfl
  -- Keep the dependent indices abstract while peeling the two prefixes.
  have V0 : V[k-2]'S=(clockSweep 512 R)[k-4]'(by rw [clockSweep_length,Len]; omega) := by
    rcases K with rfl | rfl <;> rfl
  rw [List.getElem?_eq_getElem S,Option.getD_some,V0,h452ClockSweepNonlastAt _ _ _ (by omega),←H0,H]
  have C : (512:Nat)*4^(k-4)=2*4^k := by
    have EK : k=k-4+4 := by omega
    calc
      _ = (2*4^4)*4^(k-4) := rfl
      _ = 2*(4^(k-4)*4^4) := by rw [Nat.mul_assoc,Nat.mul_comm (4^4)]
      _ = _ := congrArg (2*·) ((Nat.pow_add (4:Nat) (k-4) 4).symm.trans
        (congrArg (fun n : Nat => (4:Nat)^n) EK.symm))
  rw [C,Nat.sub_sub]
  congr 1
  omega

theorem h452GapStartupWallLower (r27 r29 U348 U349 : Nat)
    (R27 : 2*r27+4294967295=2*U349+3-1073741824)
    (R29 : 2*r29+4294967295=2*U348+3-4294967296) :
    2*U349-4880034173≤2*(r27+2074350285-1+2)+3 ∧
    2*U348-4880034173≤2*r29+3709900431-16 := by omega

#print axioms h452GapStartupTwoReads
#print axioms h452GapStartupWallLower
end BB6.H452
