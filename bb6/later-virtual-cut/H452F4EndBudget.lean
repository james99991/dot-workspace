import H452F4EndExact
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def h452UpperEDebt : Nat :=
  4*4^366+3660025632*4^352+2340267520*4^350+44531702

theorem h452UpperEAffine (j p : Nat)
    (Scale : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6) :
    2*p+1+2-4*4^366-(2340267520*4^350-108*4^5)-44642304+1 =
      1048576*4^(j+360)-h452UpperEDebt := by
  let N := (4:Nat)^(j+360)
  have D : 4^(j+367)=16384*N := by
    rw [show j+367=(j+360)+7 by omega,Nat.pow_add,show (4:Nat)^7=16384 by decide,Nat.mul_comm]
  rw [D] at Scale
  have B : (4:Nat)^360≤N := Nat.pow_le_pow_right (by decide) (by omega)
  have C : (76250534:Nat)*4^353≤16384*4^360 := by decide +kernel
  have Pay : (16:Nat)*76250534*4^353+4*4^366+
      (2340267520*4^350-108*4^5)+44642304≤1048576*4^360 := by decide +kernel
  have H : (16:Nat)*76250534*4^353=3660025632*4^352+1220008544*4^352 := by decide +kernel
  have F : (108:Nat)*4^5+10=44642304-44531702 := by decide
  have N0 : (108:Nat)*4^5≤2340267520*4^350 := by decide +kernel
  change _=1048576*N-h452UpperEDebt
  unfold h452UpperEDebt
  omega

theorem h452F4FifthAndSixth (j p x y z u s t : Nat) (W R B : List Nat)
    (LW : W.length=366) (Len : R.length=364) (LB : B.length=7)
    (Scale : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6)
    (Full : (h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]).2.2.1=x::y::z::u::R)
    (Tail : B=(((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14).drop 345) :
    let V := clockSweep 148 (clockSweep (256*(4^344-1)) (clockSweep (2340267456*4^345) B))
    V[4]?.getD 0=39040273408*4^349+27647 ∧
    (V[5]?.getD 0)%2=1 ∧ 100000000000*4^350≤V[5]?.getD 0 ∧
    V[5]?.getD 0-44642304+1=1048576*4^(j+360)-h452UpperEDebt := by
  intro V
  let G := ((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14
  have BAt (i : Nat) (I : i<7) : B[i]'(by omega)=G[345+i]?.getD 0 := by
    have H := congrArg (fun A : List Nat => A[i]?.getD 0) Tail
    simpa only [List.getElem?_eq_getElem (by omega : i<B.length),Option.getD_some,List.getElem?_drop,G] using H
  have H := h452PostThinFixedEndExact j p x y z u s t W R LW Len Scale Full
  have F4 : V[4]?.getD 0=39040273408*4^349+27647 := by
    change (clockSweep 148 (clockSweep (256*(4^344-1)) (clockSweep (2340267456*4^345) B)))[4]?.getD 0=_
    rw [h452F4OlderTailSweep B 4 (by omega),BAt 4 (by decide),show 345+4=349 by decide]
    change G[349]?.getD 0-_ = _
    rw [H.1]
  have F5 : V[5]?.getD 0 =
      2*p+1+2-4*4^366-(2340267520*4^350-108*4^5) := by
    change (clockSweep 148 (clockSweep (256*(4^344-1)) (clockSweep (2340267456*4^345) B)))[5]?.getD 0=_
    rw [h452F4OlderTailSweep B 5 (by omega),BAt 5 (by decide),show 345+5=350 by decide]
    exact congrArg (fun a : Nat => a-(2340267520*4^350-108*4^5)) H.2
  have U : (4:Nat)^367≤4^(j+367) := Nat.pow_le_pow_right (by decide) (by omega)
  have PP : 4*4^366+(2340267520*4^350-108*4^5)+100000000000*4^350≤2*p+1+2 := by
    have M : (4:Nat)*4^366+(2340267520*4^350-108*4^5)+100000000000*4^350≤48*4^367 := by decide +kernel
    rw [Scale]
    omega
  have Even : ((4:Nat)*4^366+(2340267520*4^350-108*4^5))%2=0 := by decide +kernel
  exact ⟨F4,by rw [F5,Nat.sub_sub]; omega,by rw [F5]; omega,by rw [F5]; exact h452UpperEAffine j p Scale⟩

theorem h452F4LastParity (B : List Nat) (LB : B.length=7)
    (Odd : ∀ w∈B, w%2=1) :
    let V := clockSweep 148 (clockSweep (256*(4^344-1)) (clockSweep (2340267456*4^345) B))
    V[6]?.getD 0%2=1 := by
  intro V
  cases B with
  | nil => simp at LB
  | cons a B =>
    cases B with
    | nil => simp at LB
    | cons b B =>
      cases B with
      | nil => simp at LB
      | cons c B =>
        cases B with
        | nil => simp at LB
        | cons d B =>
          cases B with
          | nil => simp at LB
          | cons e B =>
            cases B with
            | nil => simp at LB
            | cons f B =>
              cases B with
              | nil => simp at LB
              | cons g T =>
                have T0 : T=[] := by apply List.length_eq_zero_iff.mp; simp only [List.length_cons] at LB; omega
                subst T
                have G := Odd g (by simp)
                simp only [V,clockSweep.eq_3,clockSweep.eq_2,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
                have E : (4*(4*(4*(4*(4*(4*148)))))+
                    4*(4*(4*(4*(4*(4*(256*(4^344-1)))))))+
                    4*(4*(4*(4*(4*(4*(2340267456*4^345)))))))%2=0 := by decide +kernel
                omega

#print axioms h452F4FifthAndSixth
#print axioms h452F4LastParity
end BB6.H452
