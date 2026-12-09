import H452F4CalibratedInput
import H452F4CutThroughBank
import ThinCalibratedF4Input
import ThinCutThroughF4
import ThinCalibratedProtected
import ThinCutThroughProtected
import ThinCalibratedBroad
import ThinCutThroughBroad
import MixedCalibratedDoubleStrip
import MixedCutThroughThin
import MixedCalibratedStrip
import MixedCutThroughStrip
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

private theorem markCalc (j : Nat) :
    4^(j+367)-76250534*4^353+1 = 4^(j+367)-dTwoPostPeelDef-1 := by
  have large : 76250534*4^353 ≤ 4^(j+367) := Nat.le_trans
    (by decide +kernel : 76250534*4^353 ≤ 4^367)
    (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
  have small : (2 : Nat) ≤ 76250534*4^353 := by decide +kernel
  unfold dTwoPostPeelDef
  omega

private theorem liftBandBudget (A R : List Nat) (a b : Nat)
    (Q : a=b) (B : ClockBudget 4 (A++(b+1)::R)) :
    ClockBudget 4 (A++(a+1)::R) :=
  Q.symm ▸ B

theorem bH452CalibratedTerminalThroughSecondBank {n : Nat} {WirePay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop} 
    (j u x0 : Nat) (cS : List Nat)
    (U : 8≤u) (J : 3≤j) (L : cS.length=j+367)
    (B : ClockBudget 32 cS) (Top : 35≤cS.head?.getD 0)
    (Old : ClockBudget (32*4^(j+14)+268435456) (cS.drop (j+14)))
    (Extra : h452UniformDeposit 32 67108864 (cS.take (cS.length-1)))
    (Odd : ∀ w∈h452FirstPeelLayout u cS, w%2=1)
    (Head :
      let N := 4^(j+360)
      let C := 76250534*4^348
      (h452FirstPeelLayout u cS).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
          233472*N+64*C-881249,25600*N+16*C-34801])
    (Rail : (cS.drop (j+361)).head?.getD 0=128*4^(j+360)+76250534*4^348-25)
    (PL : (cS.drop (j+360)).head?.getD 0=480*4^(j+360)+76250534*4^347+2*x0+3)
    (P4 : (cS.drop (j+362)).head?.getD 0=8704*4^(j+360)+76250534*4^349-317)
    (Broad : ∀ r : Nat, 4≤r → r≤347 →
      32*4^(j+13+r)+76250534*4^r+9≤(cS.drop (j+13+r)).head?.getD 0)
    (Wide : ∀ (i : Nat) (I : i<cS.length), j-2≤i → i≤j+16 → 32*4^i+8589934595≤cS[i])
    (Wire : ∀ (p : Nat) (U : List Nat), U.length=j+366 →
      (∀ r : Nat, 2≤r → r≤346 → 32*4^(j+13+r)+1≤cS[j+13+r]?.getD 0 →
        U[351-r]?.getD 0=((cS[j+13+r]?.getD 0-28*4^(j+13+r))-4*4^(j+13+r)-3)/2) →
      (∀ q : Nat, 1≤q → q<j →
        2*U[365+(j-1-q)]?.getD 0=cS[q]?.getD 0-(32*4^q+3)) →
      (∀ i : Nat, i<15 →
        2*U[364-i]?.getD 0+2=cS[j+i]?.getD 0-(32*4^(j+i)+1)) →
      (17≤j → 10≤u → (∀ q : Nat, 11≤q → q<j → 80*4^q+1≤cS[q]?.getD 0) → H452StripTailPaid j U) →
      (2*U[j+364]?.getD 0=cS.head?.getD 0-35 ∧ U[j+365]?.getD 0=u-5) →
      H452StripWireContext p U WirePay Carry)
    (H : MacroAt n ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS)
          [(.W,1),(.O,1)],[(.O,0)]⟩) :
    H452SecondBankGoal n j x0 WirePay Carry := by
  obtain ⟨t,A,nt,LA,B0,B1,DS,Last,MRail,FL,F4,F5,F6,AWide,Lead,Read,HeadRead,At⟩ :=
    bH452StripSecondCutOfCalibratedTerminalF4Accurate (G:=True) j u x0 cS J (by omega) L B Top Old Extra Odd Head Rail PL P4 (by intro _; exact Broad) Wide H
  rw [markCalc j] at At
  have Eq : 4*4^A.length=4^(j+366+1) :=
    (congrArg (fun k : Nat => 4*4^k) LA).trans
      ((Nat.mul_comm 4 (4^(j+366))).trans (Nat.pow_succ 4 (j+366)).symm)
  have BV : ClockBudget 4 (A++(4*4^A.length+1)::[4*4^(j+367)+1,48*4^(j+367)+1]) :=
    liftBandBudget A [4*4^(j+367)+1,48*4^(j+367)+1] _ _ Eq B0
  have Q : 3≤48*4^(j+367)+1 := by
    have H := Nat.one_le_pow (j+367) 4 (by decide)
    omega
  rw [List.getElem?_eq_getElem (by omega : j+360<A.length),Option.getD_some] at FL
  rw [List.getElem?_eq_getElem (by omega : j+362<A.length),Option.getD_some] at F4
  rw [List.getElem?_eq_getElem (by omega : j+363<A.length),Option.getD_some] at F5
  rw [List.getElem?_eq_getElem (by omega : j+364<A.length),Option.getD_some] at F6
  have Next := bH452PostPeelCutThroughSecondBank (n:=t)
    j (2*(u-4)) x0 A [4*4^(j+367)+1,48*4^(j+367)+1] [(.Z,0),(.W,0),(.Z,0),(.O,0)]
    LA (by omega) (48*4^(j+367)+1) rfl rfl rfl Q (by omega) (by omega) B1 DS Last MRail (AWide True.intro) FL F4 F5 F6 Lead BV
    (by
      intro p U LU Slots Trace Right TailPay
      apply Wire p U LU
      · intro r r0 r1 Paid
        have E := Slots (351-r) (by omega)
        rwa [show j+365-(351-r+1)=j+13+r by omega,Read _ (by omega) (by omega) Paid] at E
      · intro q low high
        have LL : q<(cS.take (cS.length-1)).length := by simp [L]; omega
        have P := (h452UniformDepositAt 32 67108864 _ Extra q LL).2
        rw [List.getElem_take] at P
        have R := Read q (by omega) (by omega) (by
          rw [List.getElem?_eq_getElem (by omega : q<cS.length),Option.getD_some]
          omega)
        have T := Trace.1 (j-1-q) (by omega)
        rw [show j-1-(j-1-q)=q by omega,R] at T
        omega
      · intro i I
        let q := j+i
        have LL : q<(cS.take (cS.length-1)).length := by simp [L,q]; omega
        have P := (h452UniformDepositAt 32 67108864 _ Extra q LL).2
        rw [List.getElem_take] at P
        have R := Read q (by dsimp [q]; omega) (by dsimp [q]; omega) (by
          rw [List.getElem?_eq_getElem (by dsimp [q]; omega : q<cS.length),Option.getD_some]
          omega)
        have T := Right i I
        change 2*U[364-i]?.getD 0+2=A[q]?.getD 0-4*4^q-1 at T
        rw [R] at T
        change 2*U[364-i]?.getD 0+2=cS[q]?.getD 0-(32*4^q+1)
        omega
      · intro J0 U0 Pay
        refine TailPay J0 (by omega) ?_
        intro q low high
        have G := Pay q low high
        rw [Read q (by omega) (by omega) (by omega)]
        omega
      · have First := Trace.1 (j-1) (by omega)
        simp only [Nat.sub_self,Nat.pow_zero,Nat.mul_one,←List.head?_eq_getElem?,HeadRead,
          show 365+(j-1)=j+364 by omega] at First
        exact ⟨by omega,by simpa only [Nat.add_comm] using (show U[365+j]?.getD 0=u-5 by have X := Trace.2; omega)⟩
      ) At
  obtain ⟨t',a',b',p',k',v',f',h',w',U',T',K',A',B',P',E',EX',Shape,At'⟩ := Next
  exact ⟨t',a',b',p',k',v',f',h',w',U',Nat.le_trans nt T',K',A',B',P',E',EX',Shape,At'⟩

#print axioms bH452CalibratedTerminalThroughSecondBank
end BB6.H452
