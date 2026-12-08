import MixedCalibratedLast
import MixedCutToPreDonorZ
import MixedCutToPreDonorUniform
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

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

theorem bH452CalibratedTerminalThroughPreDonorZ {n : Nat}
    (j u : Nat) (cS : List Nat)
    (U : 5≤u) (L : cS.length=j+367)
    (B : ClockBudget 32 cS) (Top : 35≤cS.head?.getD 0)
    (Extra : h452UniformDeposit 32 2 (cS.take (cS.length-1)))
    (Odd : ∀ w∈h452FirstPeelLayout u cS, w%2=1)
    (Head :
      let N := 4^(j+360)
      let C := 76250534*4^348
      (h452FirstPeelLayout u cS).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
          233472*N+64*C-881249,25600*N+16*C-34801])
    (H : MacroAt n ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS)
          [(.W,1),(.O,1)],[(.O,0)]⟩) :
    ∃ (t p z : Nat) (R : List Nat), n≤t ∧ R.length=j+366 ∧
      z=h452StripControl1+1 ∧
      2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6 ∧
      MacroAt t ⟨.mEL,(.O,1)::(.W,228751602*4^353-3)::(.O,0)::(.W,2*z+2)::(.Z,1)::
        h452PostBandTurnStack R [(.W,1),(.O,1)],
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
  obtain ⟨t,A,nt,LA,B0,B1,Last,At⟩ :=
    bH452UniformSecondCutLastOfCalibratedTerminal j u cS (by omega) L B Top Extra Odd Head H
  rw [markCalc j] at At
  have Eq : 4*4^A.length=4^(j+366+1) :=
    (congrArg (fun k : Nat => 4*4^k) LA).trans
      ((Nat.mul_comm 4 (4^(j+366))).trans (Nat.pow_succ 4 (j+366)).symm)
  have BV : ClockBudget 4 (A++(4*4^A.length+1)::[4*4^(j+367)+1,48*4^(j+367)+1]) :=
    liftBandBudget A [4*4^(j+367)+1,48*4^(j+367)+1] _ _ Eq B0
  have Q : 3≤48*4^(j+367)+1 := by
    have H := Nat.one_le_pow (j+367) 4 (by decide)
    omega
  have Next := bH452PostPeelCutToPreDonorWithZ (n:=t)
    j (2*(u-4)) A [4*4^(j+367)+1,48*4^(j+367)+1] [(.Z,0),(.W,0),(.Z,0),(.O,0)]
    LA (48*4^(j+367)+1) rfl rfl Q (by omega) (by omega) B1 Last BV At
  obtain ⟨t',p,z,R,T,LR,ZZ,O,At'⟩ := Next
  exact ⟨t',p,z,R,Nat.le_trans nt T,LR,ZZ,O,At'⟩

#print axioms bH452CalibratedTerminalThroughPreDonorZ
end BB6.H452
