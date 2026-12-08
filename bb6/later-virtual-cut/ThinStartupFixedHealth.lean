import ThinOldRailAffineFirst
import ThinBroadHealth
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452PostThinStartupFixedSecond (p x y z u s t : Nat) (W R : List Nat)
    (L : W.length=366) (Len : R.length=364)
    (Full : (h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]).2.2.1=
      x::y::z::u::R) :
    ((((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14)[348]?).getD 0 =
      2340267520*4^348+2783243 := by
  rw [h452PostThinStartupWord _ _ p x y z u s t W R L Len Full 348 (by decide)]
  simp only [Nat.sub_self,List.getElem_cons_zero]
  decide +kernel

theorem h452FixedThreeStartupDeposits (j : Nat) :
    let N := 4^(j+360)
    let C := 76250534*4^348
    (9760068352*4^345+2≤4096*N+38125267*4^349-161) ∧
    (9760068352*4^346+2≤12288*N+8*C-17403) ∧
    (9760068352*4^347+2≤114688*N+32*C-440627) := by
  intro N C
  have B : 881249≤(4:Nat)^(j+360) :=
    Nat.le_trans (by decide +kernel : 881249≤4^360)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have C0 : 9760068352*4^345=38125267*(4:Nat)^349 := by decide +kernel
  have C1 : 9760068352*4^346=8*(76250534*(4:Nat)^348) := by decide +kernel
  have C2 : 9760068352*4^347=32*(76250534*(4:Nat)^348) := by decide +kernel
  change _≤4096*4^(j+360)+38125267*4^349-161 ∧
    (_≤12288*4^(j+360)+8*(76250534*4^348)-17403) ∧
    (_≤114688*4^(j+360)+32*(76250534*4^348)-440627)
  rw [C0,C1,C2]
  omega

theorem h452CalibratedSecondCutTwoTail (j y a : Nat) (W : List Nat)
    (L : W.length=j+365) :
    let N := 4^(j+360)
    let C := 76250534*4^348
    let b := 8192*N+128*C+1391619
    let c := 116736*N+32*C-440626
    let d := 12800*N+8*C-17401
    let V := h452NormalizeCutOld y a b c d W
    V[j+363]'(by rw [h452NormalizeCutOldLength]; omega)=24832*N+16*C-34801 ∧
      V[j+364]'(by rw [h452NormalizeCutOldLength]; omega)=230400*N+64*C-881249 := by
  intro N C b c d V
  have LN : V.length=j+366 := by dsimp only [V]; rw [h452NormalizeCutOldLength,L]
  have W4 : 4≤(W++[0]).length := by simp only [List.length_append,L,List.length_cons,List.length_nil]; omega
  have E := h452NormalizeEarlyWrites a b c d (W++[0]) W4
  have N0 : 881249≤N :=
    Nat.le_trans (by decide +kernel : 881249≤4^360)
      (Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  · have Q := h452NormalizeCutAtRaw y a b c d W (j+363) (by omega) (by change j+363<V.length; omega)
    have K : W.length+1-(j+363)=3 := by omega
    have H : j+363-1=j+362 := by omega
    simp only [K,E.2.2,H] at Q
    change V[j+363]'(by omega)=2*(d-2)+1-(48*4^(j+362)-4) at Q
    rw [Q]
    have T : (4:Nat)^(j+362)=16*N := by dsimp only [N]; rw [show j+362=(j+360)+2 by omega,Nat.pow_add,show (4:Nat)^2=16 by decide,Nat.mul_comm]
    rw [T]
    dsimp only [d]
    omega
  · have Q := h452NormalizeCutAtRaw y a b c d W (j+364) (by omega) (by change j+364<V.length; omega)
    have K : W.length+1-(j+364)=2 := by omega
    have H : j+364-1=j+363 := by omega
    simp only [K,E.2.1,H] at Q
    change V[j+364]'(by omega)=2*(c-1)+1-(48*4^(j+363)-4) at Q
    rw [Q]
    have T : (4:Nat)^(j+363)=64*N := by dsimp only [N]; rw [show j+363=(j+360)+3 by omega,Nat.pow_add,show (4:Nat)^3=64 by decide,Nat.mul_comm]
    rw [T]
    dsimp only [c]
    omega

#print axioms h452PostThinStartupFixedSecond
#print axioms h452FixedThreeStartupDeposits
#print axioms h452CalibratedSecondCutTwoTail
end BB6.H452
