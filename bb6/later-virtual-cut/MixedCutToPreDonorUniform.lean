import MixedUniformMark
import MixedFixedUniform
import MixedUniformZero
import MixedUnifiedReturn
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem o2PrefixSweep (k p q : Nat) (P : List Nat) :
    clockSweep k (P++[p,q]) =
      sweepOlderPrefix k P++[p-k*4^P.length,q+4*(k*4^P.length)] := by
  induction P generalizing k with
  | nil => simp [clockSweep,sweepOlderPrefix]
  | cons a P ih =>
    have E : clockSweep k ((a::P)++[p,q])=(a-k)::clockSweep (4*k) (P++[p,q]) := by
      cases P <;> rfl
    rw [E,ih]
    simp only [sweepOlderPrefix,List.length_cons,Nat.pow_succ,List.cons_append]
    rw [show k*(4^P.length*4)=(4*k)*4^P.length by ac_rfl]

theorem h452PostBandUniformSweepRails (A : List Nat) (q : Nat) (L : A.length=351)
    (B : h452UniformDeposit 1220008536 2 A) (Q : 3≤q) (O : q%2=1) :
    ∀ b ∈ clockSweep 1220008536 (A++[1220008542*4^352-1,q]), b%2=1 ∧ 3≤b := by
  rw [o2PrefixSweep,L]
  have C : 1220008542*4^352-1-1220008536*4^351=228751602*4^353-1 := by decide +kernel
  rw [C]
  have E : (228751602*4^353-1)%2=1 ∧ 3≤228751602*4^353-1 := by decide +kernel
  have E' : (q+4*(1220008536*4^351))%2=1 ∧ 3≤q+4*(1220008536*4^351) := by
    constructor <;> omega
  have F := h452UniformSpend 1220008536 1220008536 2 A (by decide) B (by decide)
  change h452UniformDeposit 0 2 _ at F
  intro b M
  rcases List.mem_append.mp M with N|N
  · have K := h452UniformAll 0 2 _ F b N
    exact ⟨K.1,by omega⟩
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at N
    rcases N with rfl|rfl <;> assumption

theorem h452UniformLedgerSplit {s e a b T U P Q}
    (H : H452LeftLedgerUniform e s a T (P++Q) b U) :
    ∃ c V, H452LeftLedgerUniform e s a T P c V ∧
      H452LeftLedgerUniform e (P.foldl (fun j k => 4*(j-k)) s) c V Q b U := by
  induction P generalizing s e a T with
  | nil => exact ⟨a,T,.nil _ _ _ _, by simpa using H⟩
  | cons p P ih =>
    cases H with
    | cons x B R =>
      obtain ⟨c,V,Z,W⟩ := ih R
      refine ⟨c,V,.cons x B Z,?_⟩
      exact W

theorem h452BudgetAllOdd (s : Nat) (P : List Nat) (B : ClockBudget s P) :
    ∀ x∈P, x%2=1 := by
  induction P generalizing s with
  | nil => simp
  | cons p P ih =>
    cases P with
    | nil => simpa [ClockBudget] using B
    | cons q Q =>
      intro x h
      rcases List.mem_cons.mp h with e|h
      · exact e.symm ▸ B.1
      · exact ih (4*s) B.2.2 x h

theorem h452AtLeastThree (A : List Nat) (L : 3≤A.length) :
    ∃ p q z U, A=p::q::z::U := by
  cases A with
  | nil => simp at L
  | cons p A =>
    cases A with
    | nil => simp at L
    | cons q A =>
      cases A with
      | nil => simp at L
      | cons z U => exact ⟨p,q,z,U,rfl⟩

theorem bH452PostPeelCutToPreDonorExactWithUniformMargin {n : Nat}
    (j a : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : A.length=j+366) (q₀ : Nat) (ER : R=[4*4^(j+367)+1,q₀])
    (ET : T=[(.Z,0),(.W,0),(.Z,0),(.O,0)]) (Qa : 3≤q₀) (A0 : 2≤a) (Aeven : a%2=0)
    (AS : h452UniformDeposit 4 2 A)
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (A++(4^(j+367)-dTwoPostPeelDef-1)::R)⟩) :
    ∃ (t p z : Nat) (U : List Nat), n≤t ∧ U.length=j+366 ∧
      2*p+1=q₀+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6 ∧
      MacroAt t ⟨.mEL,(.O,1)::(.W,228751602*4^353-3)::(.O,0)::(.W,2*z+2)::(.Z,1)::
        h452PostBandTurnStack U [(.W,1),(.O,1)],
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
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
  obtain ⟨t,c,y,Z,Q,W,Nt,LZ,LQ,Oy,D0,D1,Cpar,D2,BZ,WZ,SZtail,DZ,Ledger,BM,HZ⟩ :=
    bH452MarkedPrefixReserveWithUniformMargin (j+14) a w 4 2 A R T (by omega) N OW
      (by decide) (by decide) V AS H
  have DS := h452PostBandDigitsSplit j
  have SF : (List.replicate j 3++h452PostBandFixedDigits).foldl (fun j k => 4*(j-k)) 4=305002136 := by
    rw [←DS.1]
    exact DS.2.2
  rw [DG] at Ledger BZ DZ BM
  simp only [DS.1,DS.2.1,SF] at Ledger BZ DZ BM
  obtain ⟨a0,U,L0,L1⟩ := h452UniformLedgerSplit Ledger
  obtain ⟨h,W0,Ha,HW,HU⟩ := h452UniformRepeatThreeSlots L0 (by decide) A0 Aeven
  rw [h452LeadingThreeSlope] at L1
  obtain ⟨l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41,LPos,LF⟩ :=
    dTwoPostPeelFixedUniformPositive (by decide : 2≤2) L1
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
          let f := postPeelO2Result ((v-5)/2) ps [u,p-10,q+40]
          have BZA : h452UniformDeposit 305002136 2 Z := BM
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
            have JB : h452UniformDeposit 305002134 2 (r::R) := by
              obtain ⟨p1,q1,F1⟩ := h452O2PrefixIndependent ((v-5)/2) ps [u] (p-10) (q+40)
              change f.1=h452O2Prefix ((v-5)/2) ps [u]++[p1,q1] at F1
              have LB : (h452O2Prefix ((v-5)/2) ps [u]).length=(r::R).length := by
                rw [h452O2PrefixLength,KL]
                simp only [List.length_cons,List.length_nil,RLen]
              have EqP := (List.append_inj' (F1.symm.trans EE) (by rfl)).1
              exact EqP ▸ RB
            obtain ⟨_,Brr,BRes⟩ := JB
            have rPos : 1≤r3 := by dsimp [r3]; omega
            have Eqq := (List.cons.inj (List.cons.inj PQ).2).1
            have qCut : 3≤q' := by dsimp only [q']; omega
            have qOdd : q'%2=1 := h452BudgetAllOdd 305002134 _ BC q' (by simp)
            have RS := h452PostBandUniformSweepRails R q' RLen BRes qCut qOdd
            have PA := LPos l41 (by simp)
            have PB := LPos l37 (by simp)
            have PAll : ∀ a ∈ [l35,l31,l29,l27,l23,l21,l19,l15,l13,l11,l7,l3,r3], 1≤a := by
              intro a ha
              simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
              rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              all_goals first | exact rPos | exact LPos _ (by simp)
            let V := h452MixedRightCoordinates l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 r3 Rd
            have VL : V.length=366 := by
              simp [V,h452MixedRightCoordinates,Rd,RLen]
            obtain ⟨P0,Q0,Z0,U0,E0⟩ := h452AtLeastThree
              (V.reverse++[l37-1,l41-1]++h::W0) (by simp [VL] <;> omega)
            have UL := congrArg List.length E0
            simp only [List.length_append,List.length_reverse,List.length_cons,VL,HW,List.length_nil] at UL
            rw [Ha,HU] at MX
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
            exact ⟨_,P0,Z0,U0,by omega,by omega,ExactScale,MV⟩

#print axioms bH452PostPeelCutToPreDonorExactWithUniformMargin
end BB6.H452
