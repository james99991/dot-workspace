import MixedDoubleNeeds
import MixedStripNeeds
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option maxRecDepth 8192

private theorem initRailB (x c e : Nat) (N : 881249≤x) (E : e≤32*c) :
    1+(128*(x*16)+e)≤116736*x+32*c-440626 := by omega
private theorem initRailC (x c e : Nat) (N : 881249≤x) (E : e≤8*c) :
    1+(128*(x*4)+e)≤12800*x+8*c-17402 := by omega

theorem h452StripPaidAfterCalibrationDouble (m C h : Nat) (W : List Nat)
    (L : W.length=m+4) (CP : 33554432≤C) (N0 : 881249≤(4:Nat)^m)
    (T : h452StripWordThresholdDouble (h::W)) :
    let N := 4^m
    h452Normalize33UniformPaid 67108864 (8192*N+128*C+1391618)
      (116736*N+32*C-440626) (12800*N+8*C-17402) h W := by
  obtain ⟨H,T⟩ := T
  apply h452StripNeedsPayDouble _ _ _ _ W ?_ ?_ ?_ H T
  · rw [L]
    change 128*4^(m+3)+33554430≤8192*4^m+128*C+1391618
    rw [Nat.pow_add,show (4:Nat)^3=64 by decide]
    omega
  · rw [L]
    change 1+(128*4^(m+2)+33554430)≤116736*4^m+32*C-440626
    rw [Nat.pow_add,show (4:Nat)^2=16 by decide]
    exact initRailB (4^m) C 33554430 N0
      (Nat.le_trans (by decide : 33554430≤32*33554432) (Nat.mul_le_mul_left 32 CP))
  · rw [L]
    change 1+(128*4^(m+1)+33554430)≤12800*4^m+8*C-17402
    rw [Nat.pow_succ]
    exact initRailC (4^m) C 33554430 N0
      (Nat.le_trans (by decide : 33554430≤8*33554432) (Nat.mul_le_mul_left 8 CP))

#print axioms h452StripPaidAfterCalibrationDouble
end BB6.H452
