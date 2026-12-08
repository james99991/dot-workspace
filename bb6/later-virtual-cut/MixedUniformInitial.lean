import MixedUniformNeeds
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452UniformPaidAfterCalibration (m C h : Nat) (W : List Nat)
    (L : W.length=m+4) (N0 : 881249≤(4:Nat)^m)
    (T : h452UniformWordThreshold (h::W)) :
    let N := 4^m
    h452Normalize33UniformPaid 2 (8192*N+128*C+1391618)
      (116736*N+32*C-440626) (12800*N+8*C-17402) h W := by
  obtain ⟨H,T⟩ := T
  apply h452UniformNeedsPay _ _ _ _ W ?_ ?_ ?_ H T
  · rw [L]
    change 128*4^(m+3)-1≤8192*4^m+128*C+1391618
    rw [Nat.pow_add,show (4:Nat)^3=64 by decide]
    omega
  · rw [L]
    change 1+(128*4^(m+2)-1)≤116736*4^m+32*C-440626
    rw [Nat.pow_add,show (4:Nat)^2=16 by decide]
    omega
  · rw [L]
    change 1+(128*4^(m+1)-1)≤12800*4^m+8*C-17402
    rw [Nat.pow_succ]
    omega

#print axioms h452UniformPaidAfterCalibration
end BB6.H452
