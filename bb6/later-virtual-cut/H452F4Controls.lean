import H452F4ExactDeposits
import H452F4StartupHeadTail
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 65536
set_option maxRecDepth 65536

private theorem h452F4TwoDebits (N d e f k b : Nat)
    (M : k+1≤N) (S : 2*d+3+b=e+f+2*k) :
    2*(N+d-k-1)+5-e-f = 2*N-b := by
  have P : 2*(N+d-k-1)+2*k+2=2*N+2*d := by omega
  omega

theorem h452F4ExactFirstThreeRight (j p x y z u s t : Nat) (U R B : List Nat)
    (LU : 366≤U.length) (Len : R.length=364) (LB : B.length=7)
    (Full : let W := (U.take 366).map (fun v => v-1)
      (h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]).2.2.1=x::y::z::u::R)
    (Tail : B=(((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14).drop 345)
    (X : U[2]?.getD 0=4096*4^(j+360)+38125267*4^349-160)
    (Y : U[1]?.getD 0=12288*4^(j+360)+8*(76250534*4^348)-17402)
    (Z : U[0]?.getD 0=114688*4^(j+360)+32*(76250534*4^348)-440626) :
    let V := clockSweep 148 (clockSweep (256*(4^344-1)) (clockSweep (2340267456*4^345) B))
    V[0]?.getD 0=8192*4^(j+360)-209 ∧
    V[1]?.getD 0=24576*4^(j+360)-34369 ∧
    V[2]?.getD 0=229376*4^(j+360)-879521 ∧ V[3]?.getD 0=2790155 := by
  intro V
  let W := (U.take 366).map (fun v => v-1)
  have LW : W.length=366 := by simp [W]; omega
  let G := ((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14
  have BAt (i : Nat) (I : i<7) : B[i]'(by omega)=G[345+i]?.getD 0 := by
    have H := congrArg (fun A : List Nat => A[i]?.getD 0) Tail
    simpa only [List.getElem?_eq_getElem (by omega : i<B.length),Option.getD_some,List.getElem?_drop,G] using H
  have VAt (i : Nat) (I : i≤2) : V[i]?.getD 0 =
      2*(U[2-i]?.getD 0-1)+5-17179869184*4^(345+i)-
      (2340267520*4^(345+i)-108*4^i) := by
    change (clockSweep 148 (clockSweep (256*(4^344-1)) (clockSweep (2340267456*4^345) B)))[i]?.getD 0=_
    rw [h452F4OlderTailSweep B i (by omega),BAt i (by omega)]
    have K := h452PostThinStartupWord _ _ p x y z u s t W R LW Len Full (345+i) (by omega)
    simp only [show 348-(345+i)=(2-i)+1 by omega] at K
    have NB : 2-i<U.length := by omega
    simpa only [G,List.getElem_cons_succ,W,List.getElem_map,List.getElem_take,List.getElem?_eq_getElem NB,Option.getD_some] using
      congrArg (fun a : Nat => a-(2340267520*4^(345+i)-108*4^i)) K
  have N : 1000000≤(4:Nat)^(j+360) :=
    Nat.le_trans (by decide +kernel : 1000000≤4^360)
      (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · have H := VAt 0 (by decide)
    have E : 2-0=2 := by decide
    have I : 345+0=345 := by decide
    simp only [E,I,X,Nat.sub_sub] at H
    refine H.trans ?_
    have P : 160+1≤4096*(4:Nat)^(j+360) := by omega
    have Q := h452F4TwoDebits (4096*4^(j+360)) (38125267*4^349) (17179869184*4^345) (2340267520*4^345-108*4^0) 160 209 P (by decide +kernel)
    rw [←Nat.mul_assoc 2 4096] at Q
    simpa only [Nat.sub_sub,Nat.reduceMul,Nat.reduceAdd] using Q
  · have H := VAt 1 (by decide)
    have E : 2-1=1 := by decide
    have I : 345+1=346 := by decide
    simp only [E,I,Y,Nat.sub_sub] at H
    refine H.trans ?_
    have P : 17402+1≤12288*(4:Nat)^(j+360) := by omega
    have Q := h452F4TwoDebits (12288*4^(j+360)) (8*(76250534*4^348)) (17179869184*4^346) (2340267520*4^346-108*4^1) 17402 34369 P (by decide +kernel)
    rw [←Nat.mul_assoc 2 12288] at Q
    simpa only [Nat.sub_sub,Nat.reduceMul,Nat.reduceAdd] using Q
  · have H := VAt 2 (by decide)
    have E : 2-2=0 := by decide
    have I : 345+2=347 := by decide
    simp only [E,I,Z,Nat.sub_sub] at H
    refine H.trans ?_
    have P : 440626+1≤114688*(4:Nat)^(j+360) := by omega
    have Q := h452F4TwoDebits (114688*4^(j+360)) (32*(76250534*4^348)) (17179869184*4^347) (2340267520*4^347-108*4^2) 440626 879521 P (by decide +kernel)
    rw [←Nat.mul_assoc 2 114688] at Q
    simpa only [Nat.sub_sub,Nat.reduceMul,Nat.reduceAdd] using Q
  · refine h452F4FourthRightFromOldestControl B (by omega) ?_
    rw [BAt 3 (by decide)]
    exact h452PostThinStartupFixedSecond p x y z u s t W R LW Len Full

#print axioms h452F4ExactFirstThreeRight
end BB6.H452
