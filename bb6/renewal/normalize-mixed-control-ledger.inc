section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem bH452MarkedPrefixReserveDetailExact {n : Nat}
    (l a w slope : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : l≤A.length) (NR : R≠[]) (Ow : w%2=1)
    (J : 4≤slope) (Je : slope%2=0)
    (BV : ClockBudget slope (A++(slope*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    let ds := (agedTallDigits A.length w).1
    let j := (ds.take l).foldl (fun j k => 4*(j-k)) slope
    ∃ t b w' A' R' T', n≤t ∧ A'.length+l=A.length ∧ R'.length=R.length ∧
      w'%2=1 ∧ slope≤j ∧ j%2=0 ∧
      b%2=(ds.take l).foldl (fun _ k => (3-k)%2) (a%2) ∧
      (b+2=a+2 ∧ l=0 ∨ slope-2≤b+2 ∧ 0<l) ∧
      ClockBudget j (A'++(j*4^A'.length+1)::R') ∧
      w'≤w ∧ R'=clockSweep (4*(w-w')) R ∧
      agedTallDigits A'.length w'=(ds.drop l,(agedTallDigits A.length w).2) ∧
      H452LeftLedger slope a T (ds.take l) b T' ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,b+2)::T',oddRelayFeed (A'++w'::R')⟩ := by
  induction l generalizing n a w slope A R T with
  | zero =>
    exact ⟨n,a,w,A,R,T,by omega,by omega,rfl,Ow,Nat.le_refl slope,Je,rfl,by exact Or.inl ⟨rfl,rfl⟩,BV,by omega,by simp only [Nat.sub_self,Nat.mul_zero,p6SweepZero],rfl,.nil _ _ _,H⟩
  | succ l ih =>
    cases A with
    | nil => simp at L
    | cons c A =>
      cases R with
      | nil => exact (NR rfl).elim
      | cons r R =>
        let P := 4^A.length
        let k := agedNextDigit (A.length+1) w
        let j := 4*(slope-k)
        let v := slope*4^(A.length+1)+1
        let d := (4*k)*P
        let w' := w-d
        let S := clockSweep (4*d) (r::R)
        let A' := sweepOlderPrefix (4*k) A
        have B0 : ClockBudget slope (c::(A++v::r::R)) := BV
        have Cpar : c%2=1 := by cases A <;> exact B0.1
        have Csize : slope+1≤c := by cases A <;> exact B0.2.1
        have Cbud : ClockBudget (4*slope) (A++v::r::R) := by cases A <;> exact B0.2.2
        let b := (c-5)/2
        have Cc : c=2*b+5 := by dsimp [b]; omega
        obtain ⟨K0,W0⟩ := postPeelNextDigitBound (A.length+1) w
        have K : k≤3 := K0
        have EP : 4^(A.length+1)=4*P := by rw [Nat.pow_succ,Nat.mul_comm]
        have ED : k*4^(A.length+1)=d := by rw [EP]; dsimp [d]; ac_rfl
        have W : d+1≤w := by have G := W0 Ow; rwa [ED] at G
        have Bk : ClockBudget (4*k) (A++w::r::R) :=
          clockBudgetReplaceMiddle (4*k) v w A (r::R) (by simp)
            (clockBudgetMono (by omega) _ Cbud) Ow W
        have HO : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::(A++w::r::R))⟩ := by
          simpa only [List.cons_append,←Cc] using H
        have HC := postPeelTallDescendList a b k (A++w::r::R) T K Bk HO
        have Lr : (A++w::r::R).length-1=A.length+(r::R).length := by simp [Nat.add_comm,Nat.add_left_comm]
        rw [Lr,postPeelClockSweepMiddle] at HC
        let n' := n+(k*coreCount (A.length+(r::R).length)+tallChildOffset k)
        change MacroAt n'
            ⟨.mBR,(.O,2)::(.W,2*b+3-k+2)::tallChildSuffix a T k,oddRelayFeed (A'++w'::S)⟩ at HC
        have EJ : 4*k+j=4*slope := by dsimp [j]; omega
        have BS := clockBudgetSweep (4*k) j (A++v::r::R) (by omega)
          (by rwa [EJ])
        rw [postPeelClockSweepMiddle] at BS
        change ClockBudget j (A'++(v-d)::S) at BS
        have LS : S.length=(r::R).length := clockSweep_length _ _
        have LA : A'.length=A.length := postPeelSweepOlderLength _ _
        have NS : S≠[] := by intro HS; rw [HS,List.length_nil,List.length_cons] at LS; omega
        have JE : j%2=0 := by dsimp [j]; omega
        have JS : slope≤j := by dsimp [j]; omega
        have BJ : ClockBudget j (A'++(j*4^A'.length+1)::S) := by
          have EQ : v-d=j*4^A'.length+1 := by
            dsimp only [v,d]
            rw [EP,LA,show slope*(4*P)=(4*slope)*P by ac_rfl,←EJ,Nat.add_mul]
            change (4*k*P+j*P)+1-4*k*P=j*P+1
            omega
          rwa [EQ] at BS
        have Onew : w'%2=1 := by
          have D0 : d%2=0 := by dsimp [d]; rw [Nat.mul_assoc]; omega
          dsimp only [w']
          omega
        have LA' : l≤A'.length := by rw [LA]; simp only [List.length_cons] at L; omega
        obtain ⟨t,f,wf,F,Q,U,T0,LF,LQ,Of,JF,EF,PF,HF,BF,NW,RS,DF,LFd,Rf⟩ :=
          ih (n:=n') (a:=2*b+3-k) (w:=w') (slope:=j) (A:=A') (R:=S)
            (T:=tallChildSuffix a T k) LA' NS Onew (by omega) JE BJ HC
        have E : agedTallDigits (c::A).length w=
            (k::(agedTallDigits A.length w').1,(agedTallDigits A.length w').2) := by
          change agedTallDigits (A.length+1) w=_
          have G : agedTallDigits (A.length+1) w =
            ((agedNextDigit (A.length+1) w)::(agedTallDigits A.length (w-k*4^(A.length+1))).1,
              (agedTallDigits A.length (w-k*4^(A.length+1))).2) := rfl
          rw [G,ED]
        have Ppar : (2*b+3-k)%2=(3-k)%2 := by omega
        dsimp only at JF EF PF BF DF ⊢
        rw [E]
        simp only [List.take_succ_cons,List.drop_succ_cons,List.foldl_cons]
        rw [Ppar,LA] at PF
        rw [LA] at JF EF BF DF LFd
        refine ⟨t,f,wf,F,Q,U,?_,?_,LQ.trans LS,Of,Nat.le_trans JS JF,EF,PF,?_,BF,?_,?_,DF,?_,Rf⟩
        · dsimp [n'] at T0
          omega
        · rw [LA] at LF
          simp only [List.length_cons]
          omega
        · exact Or.inr ⟨by rcases HF with ⟨G,_⟩|⟨G,_⟩ <;> omega,by omega⟩
        · dsimp [w'] at NW
          omega
        · rw [RS,show S=clockSweep (4*d) (r::R) from rfl,clockSweep_add]
          have Wsum : 4*d+4*(w'-wf)=4*(w-wf) := by
            dsimp [w'] at NW ⊢
            omega
          rw [Wsum]
        · exact .cons b (Cc ▸ Csize) LFd

#print axioms bH452MarkedPrefixReserveDetailExact
end
section
theorem bH452PostPeelCutThroughMixedBandControl {n : Nat}
    (j a : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : A.length=j+366) (q₀ : Nat) (ER : R=[4*4^(j+367)+1,q₀])
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (A++(4^(j+367)-dTwoPostPeelDef-1)::R)⟩) :
    ∃ (t a0 l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3 : Nat)
        (U : List (TokL × Nat)) (S : List Nat) (last : Nat),
      n≤t ∧ S.length=351 ∧ H452LeftLedger 4 a T (List.replicate j 3) a0 U ∧
      MacroAt t (h452PostBandMixedResult l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
        ((.Z,0)::(.W,a0)::U) (S++[1220008542*4^352-1,last])) := by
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
  obtain ⟨t,c,y,Z,Q,W,Nt,LZ,LQ,Oy,D0,D1,Cpar,D2,BZ,WZ,SZtail,DZ,Ledger,HZ⟩ :=
    bH452MarkedPrefixReserveDetailExact (j+14) a w 4 A R T (by omega) N OW
      (by decide) (by decide) V H
  have DS := h452PostBandDigitsSplit j
  have SF : (List.replicate j 3++h452PostBandFixedDigits).foldl (fun j k => 4*(j-k)) 4=305002136 := by
    rw [←DS.1]
    exact DS.2.2
  rw [DG] at Ledger BZ DZ
  simp only [DS.1,DS.2.1,SF] at Ledger BZ DZ
  obtain ⟨a0,U,L0,L1⟩ := Ledger.split
  rw [h452LeadingThreeSlope] at L1
  obtain ⟨l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41,LF⟩ :=
    dTwoPostPeelFixedLedgerShape L1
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
            exact ⟨_,a0,l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41,r3,U,R,q',
              by omega,RLen,L0,MX⟩

#print axioms bH452PostPeelCutThroughMixedBandControl
end
section
theorem h452PeelPrefixSweepZero (R : List Nat) : sweepOlderPrefix 0 R=R := by
  induction R with
  | nil => rfl
  | cons h R ih => simp [sweepOlderPrefix,ih]

theorem h452PeelPrefixSweepAdd (a b : Nat) (R : List Nat) :
    sweepOlderPrefix a (sweepOlderPrefix b R)=sweepOlderPrefix (a+b) R := by
  induction R generalizing a b with
  | nil => rfl
  | cons h R ih =>
    simp only [sweepOlderPrefix,ih,List.cons.injEq]
    constructor <;> (first | rfl | omega | simp only [Nat.mul_add])

theorem h452PeelPrefixSweepDrop (a l : Nat) (R : List Nat) :
    (sweepOlderPrefix a R).drop l=sweepOlderPrefix (a*4^l) (R.drop l) := by
  induction l generalizing a R with
  | zero => simp
  | succ l ih =>
    cases R with
    | nil => rfl
    | cons h R =>
      simp only [sweepOlderPrefix,List.drop_succ_cons,ih,Nat.pow_succ]
      rw [show (4*a)*4^l=a*(4^l*4) by ac_rfl]

theorem h452PeelPrefixSweepLast (a : Nat) (R : List Nat) :
    (sweepOlderPrefix a R).getLast?=R.getLast?.map (fun h => h-a*4^(R.length-1)) := by
  induction R generalizing a with
  | nil => rfl
  | cons h R ih =>
    cases R with
    | nil => simp [sweepOlderPrefix]
    | cons x R =>
      change ((h-a)::sweepOlderPrefix (4*a) (x::R)).getLast? =
        ((h::x::R).getLast?).map (fun z => z-a*4^((h::x::R).length-1))
      have N : sweepOlderPrefix (4*a) (x::R)≠[] := by simp [sweepOlderPrefix]
      rw [List.getLast?_cons_of_ne_nil N,ih,List.getLast?_cons_cons]
      simp only [List.length_cons,Nat.add_sub_cancel,Nat.pow_succ]
      rw [show (4*a)*4^R.length=a*(4^R.length*4) by ac_rfl]
#print axioms h452PeelPrefixSweepAdd
#print axioms h452PeelPrefixSweepDrop
#print axioms h452PeelPrefixSweepLast
end
section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem bH452MarkedPrefixReserveDetailSuffix {n : Nat}
    (l a w slope : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : l≤A.length) (NR : R≠[]) (Ow : w%2=1)
    (J : 4≤slope) (Je : slope%2=0)
    (BV : ClockBudget slope (A++(slope*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++w::R)⟩) :
    let ds := (agedTallDigits A.length w).1
    let j := (ds.take l).foldl (fun j k => 4*(j-k)) slope
    ∃ t b w' A' R' T', n≤t ∧ A'.length+l=A.length ∧ R'.length=R.length ∧
      w'%2=1 ∧ slope≤j ∧ j%2=0 ∧
      b%2=(ds.take l).foldl (fun _ k => (3-k)%2) (a%2) ∧
      (b+2=a+2 ∧ l=0 ∨ slope-2≤b+2 ∧ 0<l) ∧
      ClockBudget j (A'++(j*4^A'.length+1)::R') ∧
      w'≤w ∧ R'=clockSweep (4*(w-w')) R ∧
      (∃ d, w=w'+d*4^A'.length ∧ A'=sweepOlderPrefix d (A.drop l)) ∧
      agedTallDigits A'.length w'=(ds.drop l,(agedTallDigits A.length w).2) ∧
      H452LeftLedger slope a T (ds.take l) b T' ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,b+2)::T',oddRelayFeed (A'++w'::R')⟩ := by
  induction l generalizing n a w slope A R T with
  | zero =>
    refine ⟨n,a,w,A,R,T,by omega,by omega,rfl,Ow,Nat.le_refl slope,Je,rfl,by exact Or.inl ⟨rfl,rfl⟩,BV,by omega,by simp only [Nat.sub_self,Nat.mul_zero,h452MarkedExactSweepZero],?_,rfl,.nil _ _ _,H⟩
    refine ⟨0,by simp,?_⟩
    simpa only [List.drop_zero] using (h452PeelPrefixSweepZero A).symm
  | succ l ih =>
    cases A with
    | nil => simp at L
    | cons c A =>
      cases R with
      | nil => exact (NR rfl).elim
      | cons r R =>
        let P := 4^A.length
        let k := agedNextDigit (A.length+1) w
        let j := 4*(slope-k)
        let v := slope*4^(A.length+1)+1
        let d := (4*k)*P
        let w' := w-d
        let S := clockSweep (4*d) (r::R)
        let A' := sweepOlderPrefix (4*k) A
        have B0 : ClockBudget slope (c::(A++v::r::R)) := BV
        have Cpar : c%2=1 := by cases A <;> exact B0.1
        have Csize : slope+1≤c := by cases A <;> exact B0.2.1
        have Cbud : ClockBudget (4*slope) (A++v::r::R) := by cases A <;> exact B0.2.2
        let b := (c-5)/2
        have Cc : c=2*b+5 := by dsimp [b]; omega
        obtain ⟨K0,W0⟩ := postPeelNextDigitBound (A.length+1) w
        have K : k≤3 := K0
        have EP : 4^(A.length+1)=4*P := by rw [Nat.pow_succ,Nat.mul_comm]
        have ED : k*4^(A.length+1)=d := by rw [EP]; dsimp [d]; ac_rfl
        have W : d+1≤w := by have G := W0 Ow; rwa [ED] at G
        have Bk : ClockBudget (4*k) (A++w::r::R) :=
          clockBudgetReplaceMiddle (4*k) v w A (r::R) (by simp)
            (clockBudgetMono (by omega) _ Cbud) Ow W
        have HO : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::(A++w::r::R))⟩ := by
          simpa only [List.cons_append,←Cc] using H
        have HC := postPeelTallDescendList a b k (A++w::r::R) T K Bk HO
        have Lr : (A++w::r::R).length-1=A.length+(r::R).length := by simp [Nat.add_comm,Nat.add_left_comm]
        rw [Lr,postPeelClockSweepMiddle] at HC
        let n' := n+(k*coreCount (A.length+(r::R).length)+tallChildOffset k)
        change MacroAt n'
            ⟨.mBR,(.O,2)::(.W,2*b+3-k+2)::tallChildSuffix a T k,oddRelayFeed (A'++w'::S)⟩ at HC
        have EJ : 4*k+j=4*slope := by dsimp [j]; omega
        have BS := clockBudgetSweep (4*k) j (A++v::r::R) (by omega)
          (by rwa [EJ])
        rw [postPeelClockSweepMiddle] at BS
        change ClockBudget j (A'++(v-d)::S) at BS
        have LS : S.length=(r::R).length := clockSweep_length _ _
        have LA : A'.length=A.length := postPeelSweepOlderLength _ _
        have NS : S≠[] := by intro HS; rw [HS,List.length_nil,List.length_cons] at LS; omega
        have JE : j%2=0 := by dsimp [j]; omega
        have JS : slope≤j := by dsimp [j]; omega
        have BJ : ClockBudget j (A'++(j*4^A'.length+1)::S) := by
          have EQ : v-d=j*4^A'.length+1 := by
            dsimp only [v,d]
            rw [EP,LA,show slope*(4*P)=(4*slope)*P by ac_rfl,←EJ,Nat.add_mul]
            change (4*k*P+j*P)+1-4*k*P=j*P+1
            omega
          rwa [EQ] at BS
        have Onew : w'%2=1 := by
          have D0 : d%2=0 := by dsimp [d]; rw [Nat.mul_assoc]; omega
          dsimp only [w']
          omega
        have LA' : l≤A'.length := by rw [LA]; simp only [List.length_cons] at L; omega
        obtain ⟨t,f,wf,F,Q,U,T0,LF,LQ,Of,JF,EF,PF,HF,BF,NW,RS,LSuf,DF,LFd,Rf⟩ :=
          ih (n:=n') (a:=2*b+3-k) (w:=w') (slope:=j) (A:=A') (R:=S)
            (T:=tallChildSuffix a T k) LA' NS Onew (by omega) JE BJ HC
        have E : agedTallDigits (c::A).length w=
            (k::(agedTallDigits A.length w').1,(agedTallDigits A.length w').2) := by
          change agedTallDigits (A.length+1) w=_
          have G : agedTallDigits (A.length+1) w =
            ((agedNextDigit (A.length+1) w)::(agedTallDigits A.length (w-k*4^(A.length+1))).1,
              (agedTallDigits A.length (w-k*4^(A.length+1))).2) := rfl
          rw [G,ED]
        have Ppar : (2*b+3-k)%2=(3-k)%2 := by omega
        dsimp only at JF EF PF BF DF ⊢
        rw [E]
        simp only [List.take_succ_cons,List.drop_succ_cons,List.foldl_cons]
        rw [Ppar,LA] at PF
        rw [LA] at JF EF BF DF LFd
        refine ⟨t,f,wf,F,Q,U,?_,?_,LQ.trans LS,Of,Nat.le_trans JS JF,EF,PF,?_,BF,?_,?_,?_,DF,?_,Rf⟩
        · dsimp [n'] at T0
          omega
        · rw [LA] at LF
          simp only [List.length_cons]
          omega
        · exact Or.inr ⟨by rcases HF with ⟨G,_⟩|⟨G,_⟩ <;> omega,by omega⟩
        · dsimp [w'] at NW
          omega
        · rw [RS,show S=clockSweep (4*d) (r::R) from rfl,clockSweep_add]
          have Wsum : 4*d+4*(w'-wf)=4*(w-wf) := by
            dsimp [w'] at NW ⊢
            omega
          rw [Wsum]
        · obtain ⟨k',Wk,Fk⟩ := LSuf
          refine ⟨k'+(4*k)*4^l,?_,?_⟩
          · have LFA : F.length+l=A.length := by simpa only [LA] using LF
            have WD : w=w'+d := by dsimp [w']; omega
            rw [WD,Wk,show d=(4*k)*4^A.length from rfl,←LFA,Nat.pow_add,Nat.add_mul]
            ac_rfl
          · rw [Fk,show A'=sweepOlderPrefix (4*k) A from rfl,h452PeelPrefixSweepDrop,
              h452PeelPrefixSweepAdd]
        · exact .cons b (Cc ▸ Csize) LFd

#print axioms bH452MarkedPrefixReserveDetailSuffix
end
section
set_option exponentiation.threshold 4096 in
/-- The right width retained by the mixed band is already determined
by the second-cut ancestry. It becomes the first left pre-donor
word after the verified reversal decreases it by two. -/
theorem h452NormalizeMixedControlAfterSweep (A : List Nat) (q : Nat) (L : A.length=351) :
    ∃ T, clockSweep 1220008536 (A++[1220008542*4^352-1,q]) =
      T++[228751602*4^353-1,q+1220008536*4^352] := by
  refine ⟨sweepOlderPrefix 1220008536 A,?_⟩
  rw [postPeelClockSweepMiddle,L]
  simp only [clockSweep,List.cons.injEq,List.nil_append]
  have C : 1220008542*4^352-1-1220008536*4^351=228751602*4^353-1 := by decide
  have E : 4*(1220008536*4^351)=1220008536*4^352 := by decide
#print axioms h452NormalizeMixedControlAfterSweep
end
section
set_option exponentiation.threshold 4096 in
/-- Adding new leading words does not affect the control coordinate
extracted second in the reversal. A restored pre-donor whose
W-width is expressed as two times that coordinate plus one
therefore has the specific constant stored width. -/
theorem h452NormalizeMixedExtractControl (A J L U : List Nat)
    (tail p q z : Nat) (N : A.length=351)
    (E : (J++(clockSweep 1220008536 (A++[1220008542*4^352-1,tail])).map
        (fun v => (v-3)/2)).reverse++L=p::q::z::U) :
    2*q+1=228751602*4^353-3 := by
  obtain ⟨S,HS⟩ := h452NormalizeMixedControlAfterSweep A tail N
  rw [HS] at E
  simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append] at E
  have E' := (List.cons.inj E).2
  have Q : (228751602*4^353-1-3)/2=q := (List.cons.inj E').1
  rw [←Q]
#print axioms h452NormalizeMixedExtractControl
end
section
set_option exponentiation.threshold 4096 in
/-- Preserve the exact oldest surviving rail through the mixed
rotation, identifying the first pre-donor left width. -/
theorem bH452PostBandMixedReturnControl {n : Nat}
    (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3 h p q z last : Nat)
    (W R U A : List Nat)
    (P : ∀ a ∈ [l35,l31,l29,l27,l23,l21,l19,l15,l13,l11,l7,l3,r3], 1≤a)
    (PA : 1≤l41) (PB : 1≤l37)
    (PR : ∀ b ∈ clockSweep 1220008536 R, b%2=1 ∧ 3≤b)
    (AL : A.length=351) (RA : R=A++[1220008542*4^352-1,last])
    (E : (h452MixedRightCoordinates l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 r3 R).reverse++
      [l37-1,l41-1]++h::W=p::q::z::U)
    (H : MacroAt n (h452PostBandMixedResult l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
      ((.Z,0)::(.W,2*h+2)::h452PostBandPullSlots W [(.Z,0),(.W,0),(.Z,0),(.O,0)]) R)) :
    MacroAt (n+18*(W.length+1)+229+7*(R.length+13))
      ⟨.mEL,(.O,1)::(.W,228751602*4^353-3)::(.O,0)::(.W,2*z+2)::(.Z,1)::
        h452PostBandTurnStack U [(.W,1),(.O,1)],
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
  let J := [l35-1,l31-1,l29-1,l27-1,l23-1,l21-1,l19-1,l15-1,l13-1,l11-1,l7-1,l3-1,r3-1]
  have EA : (J++(clockSweep 1220008536 (A++[1220008542*4^352-1,last])).map
      (fun v => (v-3)/2)).reverse++([l37-1,l41-1]++h::W)=p::q::z::U := by
    simpa only [J,h452MixedRightCoordinates,RA,List.append_assoc] using E
  have C := h452NormalizeMixedExtractControl A J ([l37-1,l41-1]++h::W) U last p q z AL EA
  have V := bH452PostBandMixedReturnExact l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3 h p q z
    W R U P PA PB PR E H
  rwa [C] at V
#print axioms bH452PostBandMixedReturnControl
end
