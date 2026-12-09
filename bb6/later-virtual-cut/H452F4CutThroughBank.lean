import H452F4PredonorCoordinates
import H452F4AfterStrip
import ThinWideControlJoin
import ThinAfterStripToF4
import ThinAfterStripProtected
import ThinAfterStripBroad
import MixedCutThroughStrip
import MixedD2ThroughThinLink
import MixedStripDoubleControls
import MixedStripDoublePlan
import MixedZeroDoubleMargins
import MixedFixedDoubleMargins
import MixedLeftStripDouble
import H452NextLateExposedSource
import H452NextLateFixedSource
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 8500000
set_option maxRecDepth 65536
theorem bH452PostPeelCutThroughSecondBank {n : Nat} {WirePay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop} 
    (j a x0 : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : A.length=j+366) (J0 : 2≤j) (q₀ : Nat) (QCan : q₀=48*4^(j+367)+1)
    (ER : R=[4*4^(j+367)+1,q₀])
    (ET : T=[(.Z,0),(.W,0),(.Z,0),(.O,0)]) (Qa : 3≤q₀) (A0 : 8≤a) (Aeven : a%2=0)
    (AS : h452UniformDeposit 4 67108864 A)
    (Old : dTwoFloorDepositBudget (4*4^(j+14)+268435456) (A.drop (j+14)))
    (ALast : A.getLast?.getD 0=4*4^(j+365)+76250534*4^352+2783241)
    (Rail : (A.drop (j+361)).head?.getD 0=16*4^(j+360)+76250534*4^348-25)
    (Broad : ∀ (k : Nat) (I : j+13+k<A.length), 4≤k → k≤347 →
      4*4^(j+13+k)+76250534*4^k+9≤A[j+13+k])
    (ExactLeft : A[j+360]'(by omega)=452*4^(j+360)+76250534*4^347+2*x0+3)
    (Fixed0 : A[j+362]'(by omega)=8256*4^(j+360)+76250534*4^349-317)
    (Fixed1 : A[j+363]'(by omega)=24832*4^(j+360)+16*(76250534*4^348)-34801)
    (Fixed2 : A[j+364]'(by omega)=230400*4^(j+360)+64*(76250534*4^348)-881249)
    (Wide : ∀ (i : Nat) (I : i<A.length), j-2≤i → i≤j+16 → 4*4^i+8589934595≤A[i])
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (Wire : ∀ (p : Nat) (U : List Nat), U.length=j+366 →
      (∀ i : Nat, i<350 → U[i]?.getD 0=(A[j+365-(i+1)]?.getD 0-4*4^(j+365-(i+1))-3)/2) →
      H452StripTailReads j a A U → H452StripExposedReads j A U →
      (17≤j → 12≤a → (∀ q : Nat, 11≤q → q<j → 52*4^q+1≤A[q]?.getD 0) → H452StripTailPaid j U) →
      H452StripWireContext p U WirePay Carry)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (A++(4^(j+367)-dTwoPostPeelDef-1)::R)⟩) :
    H452SecondBankGoal n j x0 WirePay Carry := by
  have LR : R.length=2 := by rw [ER]; rfl
  let w := 4^(j+367)-dTwoPostPeelDef-1
  have K : dTwoPostPeelDef+2≤(4:Nat)^(j+367) := Nat.le_trans
    (by decide +kernel : dTwoPostPeelDef+2≤4^367)
    (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
  have J : dTwoPostPeelDef%2=0 := by decide +kernel
  have P : (4:Nat)^(j+367)%2=0 := by
    rw [Nat.pow_add,Nat.mul_mod,show (4:Nat)^367%2=0 by decide +kernel]
    simp
  have OW : w%2=1 := by dsimp only [w]; omega
  have N : R≠[] := by intro Z; simp [Z] at LR
  have DG : agedTallDigits A.length w=(List.replicate j 3++dTwoPostPeelFloor,1) := by
    rw [L]
    exact dTwoPostPeelDigits j
  obtain ⟨t,c,y,Z,Q,W,Nt,LZ,LQ,Oy,D0,D1,Cpar,D2,BZ,WZ,SZtail,DZ,Ledger,LInput,BM,ExactZ,HZ⟩ :=
    bH452MarkedPrefixWithInputLedger (j+14) a w 4 67108864 A R T (by omega) N OW
      (by decide) (by decide) V AS H
  have DS := h452PostBandDigitsSplit j
  have SF : (List.replicate j 3++h452PostBandFixedDigits).foldl (fun j k => 4*(j-k)) 4=305002136 := by
    rw [←DS.1]
    exact DS.2.2
  rw [DG] at Ledger LInput BZ DZ BM ExactZ
  simp only [DS.1,DS.2.1,SF] at Ledger LInput BZ DZ BM ExactZ
  obtain ⟨h,W0,l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41,HPos,HW,WP,WH,TailReads,LPos,LF,FixedReads⟩ :=
    h452WideLeftControlsWithRegisterTrace j a c A T W J0 L A0 Aeven AS
      LInput (by intro i I M K; exact Wide i I M (by omega))
  let a0 := 2*h+2
  let U := h452MixedUniformLeftSlots W0 T
  have SZ : Z.length=352 := by omega
  have SQ : Q.length=2 := LQ.trans LR
  have Zy : y=1 := by rw [←SZ] at DZ; exact dTwoPostPeelOnlyZeroDigits Z.length y DZ
  have PQ : Q=[1220008544*4^352+1,q₀+16*(4^(j+367)-76250534*4^353)] := by
    rw [SZtail,Zy,ER]
    exact h452NormalizeBootstrapMiddleOfDeficit j q₀
  have W5 : 5≤c+2 := by
    have H := congrArg (fun (l : List (TokL × Nat)) => l[3]?.map Prod.snd) LF
    simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.some.injEq] at H
    omega
  have Cpar' : c%2=1 := by
    rw [DG] at Cpar
    simp only [DS.1,List.foldl_append] at Cpar
    exact Cpar
  have ZN := List.length_reverse (as:=Z)
  cases E : Z.reverse with
  | nil => simp [E,SZ] at ZN
  | cons u S =>
    cases E' : S with
    | nil => simp [E,E',SZ] at ZN
    | cons v S =>
      rw [E'] at E
      cases Q with
      | nil => simp at SQ
      | cons p Q =>
        cases Q with
        | nil => simp at SQ
        | cons q Q =>
          have QQ : Q=[] := by simpa using SQ
          subst Q
          rw [Zy] at HZ
          change ClockBudget (305002134+2) (Z++((305002134+2)*4^Z.length+1)::[p,q]) at BZ
          obtain ⟨BC,BF⟩ := bH452PostPeelZeroBandWithSpare 305002134 u v p q (c+2) Z S W E
            (by omega) W5 (by decide) BZ HZ
          let ps := dTwoPostPeelSlots (S++[c+2])
          have UValue : u=610004272*4^351+2783241 := by
            have LDrop : (A.drop (j+14)).length=352 := by rw [List.length_drop,L]; omega
            have ND : A.drop (j+14)≠[] := by intro H; simp [H] at LDrop
            have AU : Z.getLast?.getD 0=u := by rw [List.getLast?_eq_head?_reverse,E]; rfl
            have AD : (A.drop (j+14)).getLast?=A.getLast? := by
              rw [List.getLast?_drop,if_neg (by omega)]
            have ZR : Z=sweepOlderPrefix (4*4^(j+14)-305002136) (A.drop (j+14)) := ExactZ
            rw [ZR,h452SweepOlderPrefixLast _ _ ND,LDrop,AD,ALast] at AU
            have G : (4:Nat)*4^(j+14)*4^351=4*4^(j+365) := by
              rw [Nat.mul_assoc,←Nat.pow_add]
            rw [Nat.sub_mul,G] at AU
            have B : (305002136:Nat)*4^351=76250534*4^352 := by decide +kernel
            have C : (610004272:Nat)*4^351=2*(76250534*4^352) := by decide +kernel
            have D : 76250534*4^352≤(4:Nat)*4^(j+365) := by
              exact Nat.le_trans (by decide +kernel : 76250534*4^352≤4*4^365)
                (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega)))
            change 4*4^(j+365)+76250534*4^352+2783241-
              (4*4^(j+365)-305002136*4^351)=u at AU
            omega
          let f := postPeelO2Result ((v-5)/2) ps [u,p-10,q+40]
          have BZA : h452UniformDeposit 305002136 2 Z := h452UniformMarginMono _ _ _ _ (by decide) BM
          have BZR := h452UniformReverse 305002136 2 Z.reverse (by simpa only [List.reverse_reverse] using BZA)
          rw [E] at BZR
          have RB := h452PostPeelUniformPrefixSpare 305002134 2 u v (c+2) S BZR
          have KL : ps.length=351 := by
            simp only [ps,dTwoPostPeelSlots_length,List.length_append,List.length_cons,List.length_nil]
            rw [E,List.length_cons,List.length_cons,SZ] at ZN
            omega
          have FL : f.1.length=354 := by
            have B := (dTwoPostPeelRepeatClock ((v-5)/2) ps [u,p-10,q+40] (by simp)).1
            simp only [List.length_cons,List.length_nil,KL] at B
            exact B
          change MacroAt (t+7*Z.length+708+f.2)
            ⟨.mBR,postPeelO2Left ((((v-5)/2)::ps).getLast?.getD 0) [] W,oddRelayFeed f.1⟩ at BF
          have ZLast : (((v-5)/2)::ps).getLast?.getD 0=(c-3)/2 :=
            h452PostBandZeroLast ((v-5)/2) c S
          rw [ZLast,LF] at BF
          have Pv : p=1220008544*4^352+1 := by exact (List.cons.inj PQ).1
          obtain ⟨V,LV,EV⟩ := h452PostPeelRepeatOldTail ((v-5)/2) ps [u,p-10,q+40] (by simp)
          have EC : postPeelO2Reserve ps.length+2=2*4^351 := by
            rw [KL]
            exact postPeelO2ReserveClosed 351
          let k := postPeelO2Reserve ps.length
          have EP : (p-10)-4*k=1220008542*4^352-1 := by
            have F : 4^352=4*4^351 := by decide +kernel
            change k+2=2*4^351 at EC
            rw [Pv,F]
            have H : 1≤(4:Nat)^351 := Nat.one_le_pow _ _ (by decide)
            omega
          change f.1=V++clockSweep k [u,p-10,q+40] at EV
          let P := V++[u-k]
          have PL : P.length=352 := by simp [P,LV,KL]
          let q' := q+40+16*k
          have EE : f.1=P++[1220008542*4^352-1,q'] := by
            rw [EV,←EP]
            simp only [P,q',List.append_assoc,clockSweep,List.singleton_append]
            rw [show 4*(4*k)=16*k by omega]
          cases ZP : P with
          | nil => simp [ZP] at PL
          | cons r R =>
            rw [ZP] at EE PL
            have RLen : R.length=351 := by simp only [List.length_cons] at PL; omega
            let Rd := R++[1220008542*4^352-1,q']
            have RN : Rd≠[] := by simp [Rd]
            change ClockBudget 305002134 f.1 at BC
            rw [EE] at BC BF
            have B0 : ClockBudget 305002134 (r::Rd) := BC
            obtain ⟨O,Y,BR⟩ := h452PostBandHeadBudget r Rd RN B0
            let r3 := (r-305002135)/2
            have RH : 2*r3+305002135=r := by dsimp [r3]; omega
            have MX := bH452PostBandMixed l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
              ((.Z,0)::(.W,a0)::U) Rd BR (by
                simpa only [h452PostBandMixedLeft,oddRelayFeed,h452MixedClockSweepZero,RH,List.cons_append] using BF)
            have Fig : h452O2Prefix ((v-5)/2) ps [u]=r::R := by
              obtain ⟨p1,q1,F1⟩ := h452O2PrefixIndependent ((v-5)/2) ps [u] (p-10) (q+40)
              change f.1=h452O2Prefix ((v-5)/2) ps [u]++[p1,q1] at F1
              have LB : (h452O2Prefix ((v-5)/2) ps [u]).length=(r::R).length := by
                rw [h452O2PrefixLength,KL]
                simp only [List.length_cons,List.length_nil,RLen]
              have EqP := (List.append_inj' (F1.symm.trans EE) (by rfl)).1
              exact EqP
            have JB : h452UniformDeposit 305002134 2 (r::R) := Fig ▸ RB
            have Large := h452OldPrefixOfSecondCutDoubleMargins j u v (c+2) r A Z S R Old ExactZ E Fig
            obtain ⟨_,Brr,BRes⟩ := JB
            have R3 : 2*4^13≤r3 := by
              have P := Large.1
              dsimp only [r3]
              have K : (4:Nat)^13=67108864 := by decide
              omega
            have rPos : 1≤r3 := Nat.le_trans (by decide : 1≤2*(4:Nat)^13) R3
            have Eqq := (List.cons.inj (List.cons.inj PQ).2).1
            have qCut : 3≤q' := by dsimp only [q']; omega
            have qOdd : q'%2=1 := h452BudgetAllOdd 305002134 _ BC q' (by simp)
            have RS := h452PostBandUniformSweepRails R q' RLen BRes qCut qOdd
            have PA : 1≤l41 := by have T := LPos l41 (by simp); omega
            have PB : 1≤l37 := by have T := LPos l37 (by simp); omega
            have PAll : ∀ a ∈ [l35,l31,l29,l27,l23,l21,l19,l15,l13,l11,l7,l3,r3], 1≤a := by
              intro a ha
              simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
              rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              all_goals first | exact rPos | apply Nat.le_trans (by decide : 1≤4294967297); exact LPos _ (by simp)
            let V := h452MixedRightCoordinates l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 r3 Rd
            have VL : V.length=366 := by
              simp [V,h452MixedRightCoordinates,Rd,RLen]
            obtain ⟨P0,Q0,Z0,U0,E0⟩ := h452AtLeastThree
              (V.reverse++[l37-1,l41-1]++h::W0) (by simp [VL] <;> omega)
            have UL := congrArg List.length E0
            simp only [List.length_append,List.length_reverse,List.length_cons,VL,HW,List.length_nil] at UL
            simp only [a0,U] at MX
            change MacroAt _ (h452PostBandMixedResult l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
              ((.Z,0)::(.W,2*h+2)::h452PostBandPullSlots W0 T) Rd) at MX
            rw [ET] at MX
            have MV := bH452PostBandMixedReturnControl l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
              h P0 Q0 Z0 q' W0 Rd U0 R PAll PA PB RS RLen rfl E0 MX
            obtain ⟨AF,AFet⟩ := h452NormalizeMixedControlAfterSweep R q' RLen
            have HScale : (q'+1220008536*4^352-3)/2=P0 := by
              unfold V h452MixedRightCoordinates Rd at E0
              rw [AFet] at E0
              simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,
                List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append] at E0
              exact (List.cons.inj E0).1
            have Qcalc : q'=q+8+8*4^352 := by
              change k+2=2*4^351 at EC
              have P4 : (4:Nat)^352=4*4^351 := by decide +kernel
              dsimp only [q']
              rw [P4]
              omega
            have OddScale : (q'+1220008536*4^352)%2=1 := by
              have P : (1220008536*(4:Nat)^352)%2=0 := by decide +kernel
              omega
            have ExactScale : 2*P0+1=q₀+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6 := by
              have Bill : 1220008544*(4:Nat)^352=1220008536*4^352+8*4^352 := by decide +kernel
              omega
            have RLast : R.getLast?.getD 0=u-k := by
              have RR : R≠[] := by intro E; simp [E] at RLen
              have PLast : P.getLast?.getD 0=u-k := by simp [P]
              rw [ZP,List.getLast?_cons_of_ne_nil RR] at PLast
              exact PLast
            have NewLast : (sweepOlderPrefix 1220008536 R).getLast?.getD 0=
                u-k-1220008536*4^350 := by
              rw [h452SweepOlderPrefixLast _ _ (by intro E; simp [E] at RLen),RLast,RLen]
            have EF : AF=sweepOlderPrefix 1220008536 R := by
              have D := h452ClockSweepPrefix 1220008536 R [1220008542*4^352-1,q'] (by simp)
              exact (List.append_inj' (AFet.symm.trans D) (by rfl)).1
            rw [←EF] at NewLast
            have AFNon : AF.reverse≠[] := by
              rw [EF]
              intro E
              have Len (k : Nat) (A : List Nat) : (sweepOlderPrefix k A).length=A.length := by
                induction A generalizing k with
                | nil => rfl
                | cons a A ih => simp only [sweepOlderPrefix,List.length_cons,ih]
              have T := Len 1220008536 R
              rw [←List.length_reverse,E,List.length_nil,RLen] at T
              omega
            cases EA : AF.reverse with
            | nil => exact (AFNon EA).elim
            | cons qz AR =>
              have HZ0 : (qz-3)/2=Z0 := by
                have Edata := E0
                unfold V h452MixedRightCoordinates Rd at Edata
                rw [AFet] at Edata
                simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,
                  List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,
                  ←List.map_reverse,EA] at Edata
                exact (List.cons.inj (List.cons.inj (List.cons.inj Edata).2).2).1
              rw [List.getLast?_eq_head?_reverse,EA] at NewLast
              change qz=u-k-1220008536*4^350 at NewLast
              have Ecalc := h452StripControlOneOfZeroEnd u UValue
              have ZExact : Z0=h452StripControl1+1 := by
                have EK : k=2*4^351-2 := by
                  change k+2=2*4^351 at EC
                  omega
                rw [←HZ0,NewLast,EK]
                exact Ecalc
              let D := [l3-1,l7-1,l11-1,l13-1,l15-1,l19-1,l21-1,l23-1,l27-1,l29-1,l31-1,l35-1,l37-1,l41-1]
              have TailEq : U0=(AF.reverse.drop 1).map (fun v => (v-3)/2)++(r3-1)::(D++h::W0) := by
                have Edata := E0
                unfold V h452MixedRightCoordinates Rd at Edata
                rw [AFet] at Edata
                simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,
                  List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,
                  ←List.map_reverse,EA] at Edata
                have E3 := (List.cons.inj (List.cons.inj (List.cons.inj Edata).2).2).2
                simpa only [D,EA,List.drop_succ_cons,List.drop_zero,List.cons_append,List.append_assoc,
                   List.singleton_append,List.nil_append] using E3.symm
              have UD : ∀ a∈D, 2*4^12≤a+1 := by
                intro a ha
                have De : D=[l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41].map (fun v => v-1) := rfl
                rw [De,List.mem_map] at ha
                obtain ⟨v,M,rfl⟩ := ha
                have P := LPos v M
                have K : 2*(4:Nat)^12≤4294967296 := by decide
                omega
              have AL : AF.length=351 := by
                rw [EF]
                exact (h452SweepOlderPrefixLength _ _).trans RLen
              have AB : dTwoFloorDepositBudget 1073741824 AF := EF.symm ▸ Large.2
              have ULen : 366≤U0.length := by omega
              obtain ⟨OldShape,H0,H1,H2⟩ := h452StripTailDoubleCases U0 AF D W0 (r3-1) h AL
                (by rfl) ULen (by omega) UD (by omega) TailEq
              have EZ : 2*P0+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6 := by
                rw [QCan] at ExactScale
                exact ExactScale
              have AB0 : dTwoFloorDepositBudget 536870912 AF :=
                dTwoFloorDepositBudgetMono (by decide) _ AB
              have Q := bH452NormalizeRepairedPreDonorThrough366 j P0 Z0 U0 AF ULen AL AB0
                OldShape (by omega) (by intro i I M K; have P := H1 i I M K; omega) H2 EZ ZExact MV
              have P2 := (h452StripPlanDoublePowers U0 AF ULen AL AB OldShape H0 H1 H2).2.2
              have Ri : j+361<A.length := by omega
              have Rail' : A[j+361]'Ri=16*4^(j+360)+76250534*4^348-25 := by
                simpa only [List.head?_drop,List.getElem?_eq_getElem Ri,Option.getD_some] using Rail
              have ZR := h452CutRailToZeroReverse j A Z L SZ Rail' ExactZ
              have SL : S.length=350 := by
                have Len := congrArg List.length E
                simp only [List.length_reverse,SZ,List.length_cons] at Len
                omega
              have SR : S[2]'(by omega)=610004272*4^347-25 := by
                simpa only [E,List.getElem_cons_succ] using ZR
              have AFMark := h452ZeroToMixedRail u v (c+2) r S R RLen SL SR Fig
              have K : AF.reverse[4]'(by rw [List.length_reverse,AL]; decide)=305002136*4^347-25 := by
                simpa only [EF] using AFMark
              have Exact := h452ReadCarriedMark AF U0 _ AL TailEq K
              have Healthy (i : Nat) (I : i<Z.reverse.length) (_ : 1≤i) (_ : i<351) :
                  Z.reverse[i]%2=1 ∧ 5≤Z.reverse[i] := by
                have M : Z.reverse[i]∈Z := by
                  simpa only [List.mem_reverse] using (List.getElem_mem I)
                have T := h452UniformAll 305002136 67108864 Z BM _ M
                exact ⟨T.1,by omega⟩
              have Pre := h452MixedOlderStartupMargins j u v (c+2) r A Z S R U0
              have BroadU : ∀ (i : Nat) (I : i<U0.length) (L0 : 4≤i) (L1 : i≤347),
                  38125267*4^i+3≤U0[351-i]'(by omega) := by
                have Tail := TailEq
                simp only [EF] at Tail
                exact Pre _ RLen SL L ExactZ E Fig (by intro i I M K; exact Healthy i I (by omega) K) Broad Tail
              have Healthy3 (i : Nat) (I : i<Z.reverse.length) (_ : 1≤i) (_ : i≤3) :
                  Z.reverse[i]%2=1 ∧ 5≤Z.reverse[i] := by
                have M : Z.reverse[i]∈Z := by
                  simpa only [List.mem_reverse] using (List.getElem_mem I)
                have T := h452UniformAll 305002136 67108864 Z BM _ M
                exact ⟨T.1,by omega⟩
              have Tail := TailEq
              simp only [EF] at Tail
              obtain ⟨A0,A1,A2⟩ := h452MixedFixedThreeStartupWordsExact j u v (c+2) r A Z S R U0
                _ RLen SL L ExactZ E Fig Healthy3 Tail Fixed0 Fixed1 Fixed2
              have HLeft := h452MixedF4LeftRail j x0 u v (c+2) r A Z S R U0
                _ RLen SL L ExactZ E Fig (by intro I; exact Healthy 5 I (by decide) (by decide)) Tail ExactLeft
              have WDO : ∀ a∈D, 4294967296≤a := by
                intro a ha
                have De : D=[l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41].map (fun v => v-1) := rfl
                rw [De,List.mem_map] at ha
                obtain ⟨v,M,rfl⟩ := ha
                have T := LPos v M
                omega
              have OLDZ (i : Nat) (I : i<Z.length) : Z[i]%2=1 ∧ 5≤Z[i] := by
                have H := h452UniformAll 305002136 67108864 Z BM _ (List.getElem_mem I)
                exact ⟨H.1,by omega⟩
              have LeadingOld := h452WideOldControlBounds j u v (c+2) r A Z S R U0
                (h::W0) D RLen SL L ExactZ E Fig OLDZ
                (by intro i I B0 B1; exact Wide i I (by omega) B1)
                (by simpa only [EF,r3,List.append_assoc,List.cons_append] using TailEq)
              have Lead := h452WideLeadingControlsJoin U0 AF D W0 (r3-1) h AL
                (by rfl) (by omega) WDO HPos WH TailEq LeadingOld
              have SlotReads : ∀ i : Nat, i<350 →
                  U0[i]?.getD 0=(A[j+365-(i+1)]?.getD 0-4*4^(j+365-(i+1))-3)/2 := by
                intro i I
                have P := h452GapPredonorRead j u v (c+2) r A Z S R U0
                  ((r3-1)::(D++h::W0)) RLen SL L ExactZ E Fig
                    (by intro k I K K1; exact Healthy k I (by omega) K1) Tail i I
                simpa only [List.getElem?_eq_getElem (by omega : j+365-(i+1)<A.length),Option.getD_some] using P
              have NewTail : H452StripTailReads j a A U0 := by
                apply h452StripRepeatSourceToTail j a h (r3-1) A U0
                  ((AF.reverse.drop 1).map (fun v => (v-3)/2)) D W0
                · simp [AL]
                · rfl
                · simpa only [List.append_assoc,List.cons_append] using TailEq
                · exact TailReads
              have Exposed : H452StripExposedReads j A U0 := by
                let C : List Nat := [l41,l37,l35,l31,l29,l27,l23,l21,l19,l15,l13,l11,l7,l3]
                have I : j+14<A.length := by omega
                have BLast : S.getLast?.getD 0 ∈ Z := by
                  rcases List.eq_nil_or_concat S with Nil | ⟨S',b,Eq⟩
                  · simp [Nil] at SL
                  · rw [List.concat_eq_append] at Eq
                    have Br : b∈Z.reverse := by rw [E,Eq]; simp
                    simpa [Eq] using Br
                have Facts := h452UniformAll 305002136 67108864 Z BM _ BLast
                have ZSource := h452LateZeroBridge j ((v-5)/2) (c+2) r r3 305002135 A Z S R [u,v] [u]
                  I (by intro Nil; simp [Nil] at SL)
                  (h452LateZeroBridgeSlope j) ExactZ (by simpa using E) Fig Facts.1
                  (by omega) RH rPos
                have B0 := (h452UniformDepositAt 4 67108864 A AS (j+14) I)
                apply h452StripExposedSource j (r3-1) A U0
                  ((AF.reverse.drop 1).map (fun v => (v-3)/2)) C (h::W0)
                · simp [AL]
                · rfl
                · simpa only [C,List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc,
                    List.cons_append,List.singleton_append,List.map_cons,List.map_nil,D,Nat.pred_eq_sub_one] using TailEq
                · intro c M
                  have P := LPos c (by simpa [C,or_comm,or_left_comm,or_assoc] using M)
                  omega
                · exact FixedReads
                · simpa only [List.getElem?_eq_getElem I,Option.getD_some] using ZSource
                · simpa only [List.getElem?_eq_getElem I,Option.getD_some] using (show 4*4^(j+14)+3≤A[j+14]'I by omega)
                · simpa only [List.getElem?_eq_getElem I,Option.getD_some] using B0.1
              refine bH452AfterStripThroughSecondBank (j:=j) (p:=P0) (x0:=x0) U0 (by omega) (by omega)
                (by omega) Exact EZ P2 A0 A1 A2 HLeft ?_ BroadU Lead (Wire P0 U0 (by omega) SlotReads NewTail Exposed
                  (fun J A0 G => h452StripTailFundingFromSource j a A U0 J L (by omega) A0 AS NewTail G)) Q
              · exact h452StripDoubleControls U0 AF D W0 (r3-1) h AL
                  (by rfl) (by omega) UD (by omega) WP TailEq

#print axioms bH452PostPeelCutThroughSecondBank
end BB6.H452
