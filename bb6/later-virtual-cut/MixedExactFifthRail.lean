import CalibratedD2Peel
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem h452RailClockHeadArithmetic (n c : Nat) (N : 1≤n) (C : c≤64*n) :
    192*n-25-(64*n-c)=128*n+c-25 := by omega

theorem h452CalibratedTailClockExact (j : Nat) (Y0 cS : List Nat)
    (LY : Y0.length=348)
    (Ancestor :
      let n := 4^(j+360)
      let Y := Y0++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249]
      cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
        (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2) :
    let n := 4^(j+360)
    let c := 76250534*4^348
    cS.drop (j+361) =
      clockSweep (64*n-c) [192*n-25,8960*n-317,27648*n-34801,241664*n-881249,
       49152*n+2783241,65536*n+1] := by
  let n := 4^(j+360)
  let c := 76250534*4^348
  let b := 16*4^(j+13)-76250534
  let Old := [192*n-25,8960*n-317,27648*n-34801,241664*n-881249,
       49152*n+2783241,65536*n+1]
  let V := (cS.take (j+15))++(dTwoFloorDepositSweep b Y0).drop 2
  have P : 4^(j+365)=1024*n := by
    dsimp only [n]
    rw [show j+365=(j+360)+5 by omega,Nat.pow_add,show (4:Nat)^5=1024 by decide,Nat.mul_comm]
  have EE : b*4^Y0.length=64*n-c := by
    rw [LY]
    dsimp only [n,c,b]
    rw [Nat.sub_mul,Nat.mul_assoc 16,←Nat.pow_add,
      show j+13+348=(j+360)+1 by omega,Nat.pow_succ,
      show ∀ a : Nat, 16*(a*4)=64*a by intro a; omega]
  change cS.drop (j+15)=(clockSweep b
      ((Y0++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249])++
        [48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2 at Ancestor
  have A : (Y0++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249])++
        [48*4^(j+365)+2783241,64*4^(j+365)+1]=Y0++Old := by
    have P48 : 48*4^(j+365)=49152*n := by rw [P,←Nat.mul_assoc]
    have P64 : 64*4^(j+365)=65536*n := by rw [P,←Nat.mul_assoc]
    simp only [P48,P64,List.append_assoc,List.cons_append,List.nil_append,Old]
  have Q : ∀ (k : Nat) (A : List Nat), (dTwoFloorDepositSweep k A).length=A.length := by
    intro k A
    induction A generalizing k with
    | nil => rfl
    | cons a A ih => simp [dTwoFloorDepositSweep,ih]
  rw [A,dTwoFloorSweepPrefix _ _ _ (by simp [Old]),EE,
    List.drop_append_of_le_length (by rw [Q,LY]; decide)] at Ancestor
  have L : cS.length=j+367 := by
    have H := congrArg List.length Ancestor
    simp only [List.length_drop,List.length_append,clockSweep_length,Old,List.length_cons,
      List.length_nil,Q,LY] at H
    omega
  have Form : cS=V++clockSweep (64*n-c) Old := by
    calc
      _ = cS.take (j+15)++cS.drop (j+15) := (List.take_append_drop _ _).symm
      _ = _ := by rw [Ancestor]; simp only [V,List.append_assoc]
  have LL : V.length=j+361 := by
    have S := congrArg List.length Form
    simp only [List.length_append,clockSweep_length,Old,List.length_cons,List.length_nil,L] at S
    omega
  change cS.drop (j+361)=clockSweep (64*n-c) Old
  rw [Form, ←LL, List.drop_left]

private theorem h452RailClockRead (n c : Nat) (R : List Nat) (NN : R≠[])
    (CN : c≤64*n) (N : 1≤n) :
    (clockSweep (64*n-c) ((192*n-25)::R)).head?.getD 0=128*n+c-25 := by
  cases R with
  | nil => exact (NN rfl).elim
  | cons x R => exact h452RailClockHeadArithmetic n c N CN

theorem h452CalibratedFifthLastExact (j : Nat) (Y0 cS : List Nat)
    (LY : Y0.length=348)
    (Ancestor :
      let n := 4^(j+360)
      let Y := Y0++[192*n-25,8960*n-317,27648*n-34801,241664*n-881249]
      cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
        (Y++[48*4^(j+365)+2783241,64*4^(j+365)+1])).drop 2) :
    (cS.drop (j+361)).head?.getD 0=128*4^(j+360)+76250534*4^348-25 := by
  let n := 4^(j+360)
  let c := 76250534*4^348
  have CC : c≤64*n := by
    dsimp only [n,c]
    rw [show j+360=(j+12)+348 by omega,Nat.pow_add,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right _
    exact Nat.le_trans (by decide : 76250534≤64*4^12)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<(4:Nat)) (by omega)))
  have T := h452CalibratedTailClockExact j Y0 cS LY Ancestor
  change cS.drop (j+361)=(clockSweep (64*n-c)
    [192*n-25,8960*n-317,27648*n-34801,241664*n-881249,49152*n+2783241,65536*n+1]) at T
  rw [T]
  exact h452RailClockRead n c _ (by simp) CC (Nat.one_le_pow _ _ (by decide))

#print axioms h452CalibratedFifthLastExact
end BB6.H452
