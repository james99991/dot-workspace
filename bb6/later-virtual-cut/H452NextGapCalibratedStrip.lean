import H452NextGapActualStrip
import H452NextGapRawFirstRead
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

theorem bH452CalibratedTerminalThroughRawIndexedStrip {n : Nat} 
    (j u x0 : Nat) (cS Qraw Traw : List Nat)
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
    (LQ : Qraw.length=352) (LT : Traw≠[])
    (Anc : cS.drop (j+15)=(clockSweep (16*4^(j+13)-76250534)
      ((debitPrefix (16*4^(j+13)-2) Qraw)++Traw)).drop 2)
    (QPay : ∀ (r : Nat) (r0 : 3≤r) (r1 : r≤346),
      64*4^(j+13+r)+7≤Qraw[r]'(by omega))
    (H : MacroAt n ⟨.mBR,passWidthStack (h452FirstPeelLayout u cS)
          [(.W,1),(.O,1)],[(.O,0)]⟩) :
    ∃ (t p : Nat) (U : List Nat), n≤t ∧ U.length=j+366 ∧
      2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6 ∧
      (∀ (r : Nat) (r0 : 3≤r) (r1 : r≤346),
        U[351-r]?.getD 0=
          ((Qraw[r]'(by omega)-60*4^(j+13+r)+76250534*4^r+2)-4*4^(j+13+r)-3)/2) ∧
      (let W := (U.take 366).map (fun v => v-1)
       let (a',b',R,dt) := h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]
       MacroAt (t+4+dt) ⟨.mBR,h452NormalizeStripLeft a' b' []
         ((.Z,1)::h452PostBandTurnStack (U.drop 366) [(.W,1),(.O,1)]),oddRelayFeed R⟩) := by
  obtain ⟨t,A,nt,LA,B0,B1,DS,Last,MRail,FL,F4,F5,F6,AWide,Lead,Read,_HeadRead,At⟩ :=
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
  have Next := bH452PostPeelCutThroughStripWithIndexedAncestry (n:=t)
    j (2*(u-4)) A [4*4^(j+367)+1,48*4^(j+367)+1] [(.Z,0),(.W,0),(.Z,0),(.O,0)]
    LA (by omega) (48*4^(j+367)+1) rfl rfl rfl Q (by omega) (by omega) B1 DS Last Lead BV At
  obtain ⟨d,p,U,td,LU,Scale,US,_,Run⟩ := Next
  refine ⟨d,p,U,Nat.le_trans nt td,LU,Scale,?_,Run⟩
  intro r r0 r1
  have P := h452GapRawFirstRead j r Qraw cS Traw LQ LT Anc (by omega) r1 (QPay r r0 r1)
  have D := Read (j+13+r) (by omega) (by omega) P.1
  have E := US (351-r) (by omega)
  rw [show j+365-(351-r+1)=j+13+r by omega,D,P.2] at E
  exact E

#print axioms bH452CalibratedTerminalThroughRawIndexedStrip
end BB6.H452
