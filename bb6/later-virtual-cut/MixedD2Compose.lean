import LaterD2Coverage
import UnifiedMixedSuffix5
namespace BB6.H452
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

private theorem laterCutMarkAt (j : Nat) :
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

theorem bH452LaterD2ThroughMixedBandOfHalfCounts {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 1≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 28≤g) (F : 6≤l)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 8*4^(j+360)+1≤y)
    (RP : ∀ (i : Nat) (I : i<R.reverse.length), 96*4^i+1≤R.reverse[i])
    (LP : ∀ (i : Nat) (I : i<L.reverse.length), 32*4^(j+13+i)+1≤L.reverse[i])
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    ∃ (t a0 l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3 : Nat)
        (U' : List (TokL × Nat)) (S : List Nat) (last : Nat),
      n≤t ∧ S.length=351 ∧
      H452LeftLedger 4 (2*(l-6)) [(.Z,0),(.W,0),(.Z,0),(.O,0)] (List.replicate j 3) a0 U' ∧
      MacroAt t (h452PostBandMixedResult l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
        ((.Z,0)::(.W,a0)::U') (S++[1220008542*4^352-1,last])) := by
  obtain ⟨t,A,nt,LA,B,At⟩ := bH452LaterD2ThroughVirtualSecondCutOfHalfCounts
    j x y z s1 s2 s3 s4 s5 s6 h g l U L R J LU LL LR Split Y G F Mark YP RP LP H
  rw [laterCutMarkAt j] at At
  have Eq : 4*4^A.length=4^(j+366+1) :=
    (congrArg (fun k : Nat => 4*4^k) LA).trans
      ((Nat.mul_comm 4 (4^(j+366))).trans (Nat.pow_succ 4 (j+366)).symm)
  have B' : ClockBudget 4 (A++(4*4^A.length+1)::[4*4^(j+367)+1,48*4^(j+367)+1]) :=
    liftBandBudget A [4*4^(j+367)+1,48*4^(j+367)+1] _ _ Eq B
  have next := bH452PostPeelCutThroughMixedBandControl (n:=t) j (2*(l-6)) A
      [4*4^(j+367)+1,48*4^(j+367)+1] [(.Z,0),(.W,0),(.Z,0),(.O,0)] LA
      (48*4^(j+367)+1) rfl B' At
  obtain ⟨t',a0,l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41,r3,U',S,last,tt,LS,Ledger,MAt⟩ := next
  exact ⟨t',a0,l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41,r3,U',S,last,
    Nat.le_trans nt tt,LS,Ledger,MAt⟩

#print axioms bH452LaterD2ThroughMixedBandOfHalfCounts
end BB6.H452
