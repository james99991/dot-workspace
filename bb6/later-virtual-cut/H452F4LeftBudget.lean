import H452F4ExactLeftRail
import H452F4RefinedReady
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452F4ProtectedLast (j x p a b c d s t : Nat) (U R A B : List Nat)
    (LU : 366≤U.length) (Len : R.length=364) (LA : A.length=344)
    (Full : let W := (U.take 366).map (fun v => v-1)
      (h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]).2.2.1=a::b::c::d::R)
    (Tail : (((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14)=A++(2340267520*4^344-25)::B)
    (X : U[4]?.getD 0=9760068352*4^343+224*4^(j+360)+x) :
    A.getLast?.getD 0=2340267520*4^343+448*4^(j+360)+2*x+3 := by
  let W := (U.take 366).map (fun v => v-1)
  have LW : W.length=366 := by simp [W]; omega
  have K := h452PostThinStartupWord _ _ p a b c d s t W R LW Len Full 343 (by decide)
  rw [Tail,List.getElem?_append_left (by omega : 343<A.length)] at K
  have L : A.getLast?.getD 0=A[343]?.getD 0 := by
    rw [List.getLast?_eq_getElem?,LA]
  rw [L]
  have GU : U[4]?.getD 0=U[4]'(by omega) := by
    rw [List.getElem?_eq_getElem (by omega : 4<U.length),Option.getD_some]
  simp only [show (348:Nat)-343=4+1 by decide,List.getElem_cons_succ,W,List.getElem_map,List.getElem_take,←GU,X] at K
  have Q : (2:Nat)*(9760068352*4^343)=17179869184*4^343+2340267520*4^343 := by decide +kernel
  have N : 1≤(4:Nat)^(j+360) := Nat.one_le_pow _ _ (by decide)
  omega

theorem h452F4LeftWidth (j x p : Nat) (A : List Nat)
    (C : A.getLast?.getD 0=2340267520*4^343+448*4^(j+360)+2*x+3)
    (H : 2*p+23=A.getLast?.getD 0-(2340267520*4^343-16)) :
    2*p+14=448*4^(j+360)+2*x+10 := by
  rw [C] at H
  have G : 16≤(2340267520:Nat)*4^343 := by decide +kernel
  omega

#print axioms h452F4ProtectedLast
#print axioms h452F4LeftWidth
end BB6.H452
