import H452EarlyBridgeArithmetic
import H452RootedFullDigits

namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def first790 := rootedFullDigits.take 790

private theorem first790Length : first790.length=790 := by decide +kernel

private theorem takeDigitOnes (k : Nat) (K : k≤334) :
    rootedFullDigits.take (790+k)=first790++List.replicate k 1 := by
  have E : rootedFullDigits =
      (first790++List.replicate 334 1)++rootedFullDigits.drop 1124 := by decide +kernel
  have G : 790+k≤(first790++List.replicate 334 1).length := by
    simp only [List.length_append,List.length_replicate,first790Length]
    omega
  calc
    _ = ((first790++List.replicate 334 1)++rootedFullDigits.drop 1124).take (790+k) :=
      congrArg (List.take (790+k)) E
    _ = first790++List.replicate k 1 := by
      have J : first790.length≤790+k := by rw [first790Length]; omega
      rw [List.take_append_of_le_length G,List.take_append,List.take_of_length_le J,first790Length]
      simp only [show 790+k-790=k by omega,List.take_replicate,Nat.min_eq_left K]

private theorem appendOneValue (ds : List Nat) :
    digitPrefixValue (ds++[1])=4*digitPrefixValue ds+1 := by
  induction ds with
  | nil => decide
  | cons m ds ih =>
    simp only [List.cons_append,digitPrefixValue,List.length_append,List.length_cons,
      List.length_nil,Nat.pow_succ,ih,Nat.mul_add]
    rw [←Nat.mul_assoc m (4^ds.length) 4, Nat.mul_comm (m*4^ds.length) 4]
    omega

private theorem repeatOneComplement (k : Nat) :
    digitPrefixValue (first790++List.replicate k 1)+earlyBridgeComplement k=4^(790+k) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have H := earlyBridgeComplementPositive k
    rw [List.replicate_succ']
    rw [←List.append_assoc,appendOneValue]
    change 4*digitPrefixValue (first790++List.replicate k 1)+1+
      (4*earlyBridgeComplement k-1)=4^(790+k+1)
    rw [Nat.pow_succ]
    omega

theorem h452EarlyBridgeDigitComplement (k : Nat) (K : k≤334) :
    digitPrefixValue (rootedFullDigits.take (790+k))+earlyBridgeComplement k=4^(790+k) := by
  rw [takeDigitOnes k K]
  exact repeatOneComplement k

theorem rootedDigitOldDeepFeePays :
    16*digitPrefixValue rootedFullDigits*4^3+512+earlyBridgeDeepFee≤16*4^1139 :=
  h452OldDeepWidthPaysEarlyBridge _ (by decide +kernel)

#print axioms h452EarlyBridgeDigitComplement
#print axioms rootedDigitOldDeepFeePays
end BB6.H452
