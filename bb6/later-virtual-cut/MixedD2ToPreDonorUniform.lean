import LaterD2Coverage
import MixedCalibratedToPreDonor
import MixedResetPeelUniform
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def H452LaterPreDonorGoal (j n : Nat) : Prop :=
    ∃ (t p z : Nat) (R : List Nat), n≤t ∧ R.length=j+366 ∧
      2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6 ∧
      MacroAt t ⟨.mEL,(.O,1)::(.W,228751602*4^353-3)::(.O,0)::(.W,2*z+2)::(.Z,1)::
        h452PostBandTurnStack R [(.W,1),(.O,1)],
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩

theorem h452UniformDepositFromIndex (q e : Nat) (A : List Nat)
    (H : ∀ i (I : i<A.length), A[i]%2=1 ∧ q*4^i+e+1≤A[i]) :
    h452UniformDeposit q e A := by
  induction A generalizing q with
  | nil => trivial
  | cons a A ih =>
    have Y := H 0 (by simp)
    change a%2=1 ∧ q*4^0+e+1≤a at Y
    refine ⟨Y.1,by simpa using Y.2,ih (4*q) ?_⟩
    intro i I
    have B := H (i+1) (by simp only [List.length_cons]; omega)
    rw [Nat.pow_succ,show q*(4^i*4)=(4*q)*4^i by ac_rfl] at B
    exact B

theorem h452RawUniformPrefixFromHalfCounts (R : List Nat)
    (H : ∀ i (I : i<R.reverse.length), 96*4^i+2≤R.reverse[i]) :
    h452UniformDeposit 192 2 (R.reverse.map (fun v => 2*v-1)) := by
  apply h452UniformDepositFromIndex
  intro i I
  have K : i<R.reverse.length := by simpa only [List.length_map] using I
  have B := H i K
  rw [List.getElem_map]
  exact ⟨by omega,by omega⟩

theorem bH452LaterD2ThroughPreDonorRawUniform {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 1≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 28≤g) (F : 7≤l)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (PRaw : h452UniformDeposit 192 2 (R.reverse.map (fun v => 2*v-1)))
    (QRaw :
      let Q := 4^(U.length+6)
      let P := 4^(U.length+1)
      dTwoFloorDepositBudget (64*4^(j+13)-28)
        ((((256*Q+x+1)::y::L).reverse.map (fun v => 2*v-1))++
          [262144*P-27,9437184*P-319,29360128*P-34803,251658240*P-881251]))
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452LaterPreDonorGoal j n := by
  let Q : Nat := 4^(U.length+6)
  let N := 1024*Q
  let P : Nat := 4^(U.length+1)
  let T := 256*Q+x
  let Ly := (T+1)::y::L
  let S := (Ly++h::R)++[g,l]
  let V := (L++h::R).map (fun v => v-1)
  let U' := V++[g-1,l-1]
  let m := 44*4^(j+14)+2*h+2
  let Pr := R.reverse.map (fun v => 2*v-1)
  have LPr : Pr.length=j+12 := by simp [Pr,LR]
  have LU' : U'.length=j+361 := by
    simp only [U',V,List.length_append,List.length_cons,List.length_nil,List.length_map,LL,LR]
    omega
  have Ppos : 1≤P := Nat.one_le_pow _ _ (by decide)
  let Past := [262144*P-27,9437184*P-319,29360128*P-34803,251658240*P-881251]
  obtain ⟨Left,HS0⟩ := h452LaterD2LowSuffixFromRaw j h y (T+1) g l L R Past LR G Mark (h452UniformToDeposit _ _ _ PRaw) QRaw
  have HS : ∀ (V : List Nat) (v w : Nat), z::s1::s2::s3::s4::s5::s6::U=V.reverse++[v,w] →
      dTwoP6SlackFrom 4 V ∧ 28≤v := by
    intro V v w E
    exact HS0 V v w (Split.symm.trans E)
  have One : ∀ a∈S, 1≤a := by
    intro a M
    dsimp only [S,Ly] at M
    simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at M
    rcases M with ((rfl | rfl | M) | rfl | M) | rfl | rfl
    · omega
    · exact Y
    · exact Left a (by simp [M])
    · exact Left a (by simp)
    · exact Left a (by simp [M])
    · omega
    · omega
  have Reset := dTwoThroughResetSevenLow x y z s1 s2 s3 s4 s5 s6 U (by omega) HS H
  have EQ : (T+1)::y::z::s1::s2::s3::s4::s5::s6::U=S := by
    dsimp only [S,Ly]
    rw [Split]
    simp only [List.cons_append]
  change MacroAt _ ⟨.mBR,passWidthStack
       ((p7SealRightEndSpent P).reverse++geoWidths 0 ((T+1)::y::z::s1::s2::s3::s4::s5::s6::U))
       passBase,[(.O,0)]⟩ at Reset
  rw [EQ] at Reset
  obtain ⟨a,p,q,b0,b1,A0,P0,Q0,B0,B1,At⟩ := bH452ResetSevenOutputCoordinates P S Ppos One Reset
  have TM : S.map (fun v => v-1)=T::(y-1)::U' := by
    simp only [S,Ly,U',V,List.map_append,List.map_cons,List.map_nil,List.cons_append]
    rw [show T+1-1=T by omega]
  rw [TM] at At
  let Qr := (Ly.reverse.map (fun v => 2*v-1))++[2*b1+1,2*b0+1,2*q+1,2*p+1]
  have Raw : dTwoFloorDepositBudget (64*4^(j+13)-28) Qr := by
    dsimp only [Qr]
    rw [show 2*b1+1=262144*P-27 by omega,show 2*b0+1=9437184*P-319 by omega,
      show 2*q+1=29360128*P-34803 by omega,show 2*p+1=251658240*P-881251 by omega]
    exact QRaw
  have M : 2*h-1=m-44*4^(j+14)-3 := by
    dsimp only [m]
    have HH := Left h (by simp)
    omega
  have Donor := h452ResetOlderDonationsSplit p q b0 b1 h Ly R (g-1) (l-1)
    (fun a K => One a (List.mem_append.mpr (Or.inl K)))
  have DX : (peelDonors p q (b0::b1::T::(y-1)::U')).reverse=Pr++(m-44*4^(j+14)-3)::Qr := by
    rw [←M]
    dsimp only [Pr,Qr]
    simpa only [Ly,U',V,List.cons_append,List.map_cons,Nat.add_sub_cancel,List.append_assoc] using Donor
  have End : peelEnd p q (b0::b1::T::(y-1)::U')=(g-1,l-2+1) := by
    change peelEnd p q ((b0::b1::T::(y-1)::V)++[g-1,l-1])=_
    rw [h452PeelFinalPair,show l-2+1=l-1 by omega]
  have PN : 4^U'.length=4096*P := by
    rw [LU']
    dsimp only [P]
    rw [LU,show j+361=(j+354+1)+6 by omega,Nat.pow_add,show (4:Nat)^6=4096 by decide,Nat.mul_comm]
  have N0 : 4^(b0::b1::T::(y-1)::U').length=1048576*P := by
    simp only [List.length_cons]
    rw [show U'.length+1+1+1+1=U'.length+4 by omega,Nat.pow_add,show (4:Nat)^4=256 by decide,PN]
    rw [show ∀ x : Nat, 4096*x*256=1048576*x by intro x; omega]
  have R0 : 2*a+3=64*4^(b0::b1::T::(y-1)::U').length+2783241 := by rw [N0,←Nat.mul_assoc]; exact A0
  have R1 : 2*p+3=61440*4^U'.length-881249 := by rw [PN,←Nat.mul_assoc]; exact P0
  have R2 : 2*q+3=7168*4^U'.length-34801 := by rw [PN,←Nat.mul_assoc]; exact Q0
  have R3 : 2*b0+3=2304*4^U'.length-317 := by rw [PN,←Nat.mul_assoc]; exact B0
  have R4 : 2*b1+3=64*4^U'.length-25 := by rw [PN,←Nat.mul_assoc]; exact B1
  obtain ⟨t,cS,Pos,Len,BC,Extra,Top,Head,Odd,Out⟩ := bH452LaterBuriedResetSevenToCalibratedPeelUniform
    j m a p q (g-1) (l-2) b0 b1 T (y-1) U' Pr Qr Mark LU' LPr DX PRaw Raw
    R0 R1 R2 R3 R4 End (by omega) (by omega) J At
  obtain ⟨t',p',z',V',P',LV',E',At'⟩ :=
    bH452CalibratedTerminalThroughPreDonorUniform j (l-2) cS (by omega) Len BC Top Extra Odd Head Out
  exact ⟨t',p',z',V',by omega,LV',E',At'⟩

theorem bH452LaterD2ThroughPreDonorOfHalfCounts {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 1≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 28≤g) (F : 7≤l)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 8*4^(j+360)+1≤y)
    (RP : ∀ (i : Nat) (I : i<R.reverse.length), 96*4^i+2≤R.reverse[i])
    (LP : ∀ (i : Nat) (I : i<L.reverse.length), 32*4^(j+13+i)+1≤L.reverse[i])
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452LaterPreDonorGoal j n := by
  have P := h452RawUniformPrefixFromHalfCounts R RP
  have Q := h452RawQCalibratedSuffix j x y L LL (h452RawOlderBeforeMarkFromHalfCounts j L LP) YP
  have E : U.length+6=j+360 := by omega
  have PF : U.length+1=j+355 := by omega
  exact bH452LaterD2ThroughPreDonorRawUniform j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y G F Mark P (by simpa only [E,PF] using Q) H


#print axioms bH452LaterD2ThroughPreDonorOfHalfCounts
end BB6.H452
