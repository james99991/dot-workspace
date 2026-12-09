import H452NextGapEntry
import H452NextGapFullWire
import H452NextGapWireCompleteBudget
import H452NextUpperExact
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536

theorem bH452LaterD2ToFundedWireElevenWithCarry {n : Nat}
    {Carry : (List (TokL × Nat)) → Nat → Prop}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 67109090≤44*4^1+2*g+2) (F : 66≤44*4^0+2*l+2)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 16*4^(j+360)≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i →
      h452QuarterCredit 15 (i+4) (44*4^(i+2)+2*R.reverse[i]+2))
    (Bottom : ∀ (i : Nat) (I : i<R.reverse.length), i<11 →
      7*4^(i+4)/2+67108868≤44*4^(i+2)+2*R.reverse[i]+2)
    (Older : ∀ (i : Nat) (I : i<L.reverse.length),
      h452QuarterCredit 13 (j+17+i) (44*4^(j+15+i)+2*L.reverse[i]+2))
    (Head : 1045*(1024*4^(j+360))/8≤3*(1216*4^(j+360)+2*x-1)+775823)
    (Payload : ∀ (p : Nat) (V : List Nat), V.length=j+366 →
      (∀ r : Nat, 2≤r → r≤346 →
        V[351-r]?.getD 0=
          ((((y::L).reverse.map (fun v => 2*v-1))[r]?.getD 0-
             60*4^(j+13+r)+76250534*4^r+2)-4*4^(j+13+r)-3)/2) →
      H452StripRawTailReads j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawExposedPays j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawTailPays j g l (R.reverse.map (fun v => 2*v-1)) V →
      H452StripWireContext p V (fun _ => True) Carry)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452ElevenGoal n j x (H452GapFullWirePaid j) Carry := by
  apply bH452SecondBankToEleven n j x (by omega) Head
  have Qp : 1≤(4:Nat)^(j+360) := Nat.one_le_pow _ _ (by decide)
  have YP0 : 8*4^(j+360)+4≤y := by omega
  refine bH452LaterD2ThroughSecondBankFromPhysicalQuarters j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y G F Mark YP0 Deep Bottom Older ?_ H
  intro p V LV Slots Tail Right Left
  unfold H452StripWireContext
  intro q r s u R A B
  dsimp only
  intro Full Len LA LB Exact Healthy Lead WideSlots
  let Q := (y::L).reverse.map (fun v => 2*v-1)
  have LQ : Q.length=347 := by simp [Q,LL]
  have Raw (r : Nat) (r0 : 2≤r) (r1 : r≤345) :
      128*4^(j+13+r)-1≤Q[r]'(by omega) ∧ Q[r]'(by omega)%2=1 := by
    have I : r<L.reverse.length := by simp only [List.length_reverse,LL]; omega
    have E : Q[r]'(by omega)=2*L.reverse[r]'I-1 := by
      simp only [Q,List.reverse_cons,List.getElem_map,List.getElem_append_left I]
    have K := (h452OldPhysicalRawQuarter (j+13+r) _).1
      (by simpa only [show j+13+r+4=j+17+r by omega,show j+13+r+2=j+15+r by omega] using Older r I)
    rw [E]
    have P : 1≤(4:Nat)^(j+13+r) := Nat.one_le_pow _ _ (by decide)
    omega
  have End : Q[346]'(by omega)=2*y-1 := by
    have I : L.reverse.length≤346 := by simp [LL]
    simp only [Q,List.reverse_cons,List.getElem_map,List.getElem_append_right I,List.length_reverse,LL,Nat.sub_self,List.getElem_cons_zero]
  have PC := Payload p V LV Slots Tail Right Left q r s u R A B Full Len LA LB Exact Healthy Lead WideSlots
  refine ⟨?_,PC.2⟩
  apply h452GapRawFullWirePayment j y h452StripControl0 h452StripControl1 p
    (2*q+9) (2*r+15) (2*s+39) (2*u+135) s u V R A B Q J (by omega) Len LA LB Full Exact Healthy LQ Raw _ Lead YP End
  intro r I K
  have E := Slots r I K
  change V[351-r]?.getD 0=((Q[r]?.getD 0-60*4^(j+13+r)+76250534*4^r+2)-4*4^(j+13+r)-3)/2 at E
  rwa [List.getElem?_eq_getElem (by omega : r<Q.length),Option.getD_some] at E

theorem bH452LaterD2ToFundedWireEleven {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 67109090≤44*4^1+2*g+2) (F : 66≤44*4^0+2*l+2)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 16*4^(j+360)≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i →
      h452QuarterCredit 15 (i+4) (44*4^(i+2)+2*R.reverse[i]+2))
    (Bottom : ∀ (i : Nat) (I : i<R.reverse.length), i<11 →
      7*4^(i+4)/2+67108868≤44*4^(i+2)+2*R.reverse[i]+2)
    (Older : ∀ (i : Nat) (I : i<L.reverse.length),
      h452QuarterCredit 13 (j+17+i) (44*4^(j+15+i)+2*L.reverse[i]+2))
    (Head : 1045*(1024*4^(j+360))/8≤3*(1216*4^(j+360)+2*x-1)+775823)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452ElevenGoal n j x (H452GapFullWirePaid j) := by
  exact bH452LaterD2ToFundedWireElevenWithCarry j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y G F Mark YP Deep Bottom Older Head
    (by intro p V LV Slots Tail Right Left; unfold H452StripWireContext; intros; exact ⟨trivial,trivial⟩) H

theorem bH452LaterD2ToFundedGapCarrying {n : Nat}
    {Carry : (List (TokL × Nat)) → Nat → Prop}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 67109090≤44*4^1+2*g+2) (F : 66≤44*4^0+2*l+2)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 16*4^(j+360)≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i →
      h452QuarterCredit 15 (i+4) (44*4^(i+2)+2*R.reverse[i]+2))
    (Bottom : ∀ (i : Nat) (I : i<R.reverse.length), i<11 →
      7*4^(i+4)/2+67108868≤44*4^(i+2)+2*R.reverse[i]+2)
    (Older : ∀ (i : Nat) (I : i<L.reverse.length),
      h452QuarterCredit 13 (j+17+i) (44*4^(j+15+i)+2*L.reverse[i]+2))
    (Head : 1045*(1024*4^(j+360))/8≤3*(1216*4^(j+360)+2*x-1)+775823)
    (Payload : ∀ (p : Nat) (V : List Nat), V.length=j+366 →
      (∀ r : Nat, 2≤r → r≤346 →
        V[351-r]?.getD 0=
          ((((y::L).reverse.map (fun v => 2*v-1))[r]?.getD 0-
             60*4^(j+13+r)+76250534*4^r+2)-4*4^(j+13+r)-3)/2) →
      H452StripRawTailReads j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawExposedPays j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawTailPays j g l (R.reverse.map (fun v => 2*v-1)) V →
      H452StripWireContext p V (fun _ => True) Carry)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    let Q : Nat := 4^(j+360)
    let N := 1024*Q
    let J := h452FirstALongJ
    let C := 224*N-1577056
    let D := 448*Q+2*x-14522+1
    let E := 1024*N-h452UpperEDebt
    let z := (61*N-383604-J)/3
    let K := D-5-2*(N-8700)-2*z
    let M := E-4*C-16*J-168
    ∃ (t h i F v17 : Nat) (W R : List Nat) (L : List (TokL × Nat)), n≤t ∧
      W.length=343 ∧ R.length=348 ∧ H452GapFullWirePaid j (((i::W).reverse.map (fun v => 2*v+3))++[2*h+5]) ∧
      (K%2=0 ∧ M%2=0 ∧ F%2=0 ∧ 102*N-168≤M) ∧
      3*K+521*N/4=3*(1216*Q+2*x-1)+2*J+775833 ∧
      R=(((i::W).reverse.map (fun v => 2*v+3))++
        [2*h+5,K-5,M-41,F+16*C+64*J+831]) ∧ H452GapLeftShape L ∧ Carry L (2*v17+768739690) ∧
      MacroAt (t+(64512*N-576*J-454189980)+3795)
        ⟨.mBR,L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*v17+768739690)::corePack R⟩ := by
  exact bH452GapEntryAfterUpper n j x
    (bH452LaterD2ToFundedWireElevenWithCarry j x y z s1 s2 s3 s4 s5 s6 h g l U L R
      J LU LL LR Split Y G F Mark YP Deep Bottom Older Head Payload H)

theorem bH452LaterD2ToFundedGap {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 67109090≤44*4^1+2*g+2) (F : 66≤44*4^0+2*l+2)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 16*4^(j+360)≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i →
      h452QuarterCredit 15 (i+4) (44*4^(i+2)+2*R.reverse[i]+2))
    (Bottom : ∀ (i : Nat) (I : i<R.reverse.length), i<11 →
      7*4^(i+4)/2+67108868≤44*4^(i+2)+2*R.reverse[i]+2)
    (Older : ∀ (i : Nat) (I : i<L.reverse.length),
      h452QuarterCredit 13 (j+17+i) (44*4^(j+15+i)+2*L.reverse[i]+2))
    (Head : 1045*(1024*4^(j+360))/8≤3*(1216*4^(j+360)+2*x-1)+775823)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    let Q : Nat := 4^(j+360)
    let N := 1024*Q
    let J := h452FirstALongJ
    let C := 224*N-1577056
    let D := 448*Q+2*x-14522+1
    let E := 1024*N-h452UpperEDebt
    let z := (61*N-383604-J)/3
    let K := D-5-2*(N-8700)-2*z
    let M := E-4*C-16*J-168
    ∃ (t h i F v17 : Nat) (W R : List Nat) (L : List (TokL × Nat)), n≤t ∧
      W.length=343 ∧ R.length=348 ∧ H452GapFullWirePaid j (((i::W).reverse.map (fun v => 2*v+3))++[2*h+5]) ∧
      (K%2=0 ∧ M%2=0 ∧ F%2=0 ∧ 102*N-168≤M) ∧
      3*K+521*N/4=3*(1216*Q+2*x-1)+2*J+775833 ∧
      R=(((i::W).reverse.map (fun v => 2*v+3))++
        [2*h+5,K-5,M-41,F+16*C+64*J+831]) ∧ H452GapLeftShape L ∧
      MacroAt (t+(64512*N-576*J-454189980)+3795)
        ⟨.mBR,L,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*v17+768739690)::corePack R⟩ := by
  have E := bH452GapEntryAfterUpper n j x
    (bH452LaterD2ToFundedWireEleven j x y z s1 s2 s3 s4 s5 s6 h g l U L R
      J LU LL LR Split Y G F Mark YP Deep Bottom Older Head H)
  obtain ⟨t,h,i,F,v17,W,R,L,Time,WL,RL,Pay,C,K,Eq,Shape,_,At⟩ := E
  exact ⟨t,h,i,F,v17,W,R,L,Time,WL,RL,Pay,C,K,Eq,Shape,At⟩

#print axioms bH452LaterD2ToFundedWireElevenWithCarry
#print axioms bH452LaterD2ToFundedWireEleven
#print axioms bH452LaterD2ToFundedGap
#print axioms bH452LaterD2ToFundedGapCarrying
end BB6.H452
