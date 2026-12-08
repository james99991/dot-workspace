import MixedCalibratedStrip
import MixedCutThroughStrip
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

def H452LaterStripGoal (j n : Nat) : Prop :=
    ∃ (t p : Nat) (U : List Nat), n≤t ∧ U.length=j+366 ∧
      U[3]?.getD 0=152501068*4^347-14 ∧
      2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6 ∧
      let W := (U.take 366).map (fun v => v-1)
      let (a',b',R0,dt) := h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]
      MacroAt (t+4+dt) ⟨.mBR,h452NormalizeStripLeft a' b' []
        ((.Z,1)::h452PostBandTurnStack (U.drop 366) [(.W,1),(.O,1)]),oddRelayFeed R0⟩

theorem bH452CalibratedTerminalThroughStrip366 {n : Nat}
    (j u : Nat) (cS : List Nat)
    (U : 6≤u) (L : cS.length=j+367)
    (B : ClockBudget 32 cS) (Top : 35≤cS.head?.getD 0)
    (Old : ClockBudget (32*4^(j+14)+134217728) (cS.drop (j+14)))
    (Extra : h452UniformDeposit 32 33554432 (cS.take (cS.length-1)))
    (Odd : ∀ w∈h452FirstPeelLayout u cS, w%2=1)
    (Head :
      let N := 4^(j+360)
      let C := 76250534*4^348
      (h452FirstPeelLayout u cS).take 5 =
        [262144*N+1,65536*N+1-1024*C,16384*N+256*C+2783241,
          233472*N+64*C-881249,25600*N+16*C-34801])
    (Rail : (cS.drop (j+361)).head?.getD 0=128*4^(j+360)+76250534*4^348-25)
    (H : MacroAt n ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS)
          [(.W,1),(.O,1)],[(.O,0)]⟩) :
    H452LaterStripGoal j n := by
  obtain ⟨t,A,nt,LA,B0,B1,DS,Last,MRail,At⟩ :=
    bH452StripSecondCutOfCalibratedTerminal j u cS (by omega) L B Top Old Extra Odd Head Rail H
  rw [markCalc j] at At
  have Eq : 4*4^A.length=4^(j+366+1) :=
    (congrArg (fun k : Nat => 4*4^k) LA).trans
      ((Nat.mul_comm 4 (4^(j+366))).trans (Nat.pow_succ 4 (j+366)).symm)
  have BV : ClockBudget 4 (A++(4*4^A.length+1)::[4*4^(j+367)+1,48*4^(j+367)+1]) :=
    liftBandBudget A [4*4^(j+367)+1,48*4^(j+367)+1] _ _ Eq B0
  have Q : 3≤48*4^(j+367)+1 := by
    have H := Nat.one_le_pow (j+367) 4 (by decide)
    omega
  have Next := bH452PostPeelCutThroughStrip366 (n:=t)
    j (2*(u-4)) A [4*4^(j+367)+1,48*4^(j+367)+1] [(.Z,0),(.W,0),(.Z,0),(.O,0)]
    LA (48*4^(j+367)+1) rfl rfl rfl Q (by omega) (by omega) B1 DS Last MRail BV At
  obtain ⟨t',p,R,T,LR,M,O,At'⟩ := Next
  exact ⟨t',p,R,Nat.le_trans nt T,LR,M,O,At'⟩

#print axioms bH452CalibratedTerminalThroughStrip366
end BB6.H452
