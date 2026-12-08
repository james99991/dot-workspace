section
/-- Each child records the actual donated head and the minimum
reserve at its position. The tape left behind is exact. -/
inductive H452LeftLedger : Nat → Nat → List (TokL × Nat) → List Nat →
    Nat → List (TokL × Nat) → Prop
  | nil (s a : Nat) (T : List (TokL × Nat)) : H452LeftLedger s a T [] a T
  | cons {s a k : Nat} {T : List (TokL × Nat)} {ks f U} (b : Nat)
      (B : s+1≤2*b+5)
      (R : H452LeftLedger (4*(s-k)) (2*b+3-k) (tallChildSuffix a T k) ks f U) :
      H452LeftLedger s a T (k::ks) f U
end
section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- A partial marked descent can leave a strict increase in the
available reserve. Subtract the completed siblings, not the
unpaid child: after leaving the first rail the reserve is
four times its previous value minus four times the digit. -/
theorem bH452MarkedPrefixReserveDetail {n : Nat}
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
      agedTallDigits A'.length w'=(ds.drop l,(agedTallDigits A.length w).2) ∧
      H452LeftLedger slope a T (ds.take l) b T' ∧
      MacroAt t ⟨.mBR,(.O,2)::(.W,b+2)::T',oddRelayFeed (A'++w'::R')⟩ := by
  induction l generalizing n a w slope A R T with
  | zero =>
    exact ⟨n,a,w,A,R,T,by omega,by omega,rfl,Ow,Nat.le_refl slope,Je,rfl,by exact Or.inl ⟨rfl,rfl⟩,BV,rfl,.nil _ _ _,H⟩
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
        obtain ⟨t,f,wf,F,Q,U,T0,LF,LQ,Of,JF,EF,PF,HF,BF,DF,LFd,Rf⟩ :=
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
        refine ⟨t,f,wf,F,Q,U,?_,?_,LQ.trans LS,Of,Nat.le_trans JS JF,EF,PF,?_,BF,DF,?_,Rf⟩
        · dsimp [n'] at T0
          omega
        · rw [LA] at LF
          simp only [List.length_cons]
          omega
        · exact Or.inr ⟨by rcases HF with ⟨G,_⟩|⟨G,_⟩ <;> omega,by omega⟩
        · exact .cons b (Cc ▸ Csize) LFd

#print axioms bH452MarkedPrefixReserveDetail
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
/-- Exact guarded left input of the fixed mixed band. -/
def h452PostBandMixedLeft (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat) (T : List (TokL × Nat)) : List (TokL × Nat) :=
  (.O,2)::(.W,0)::(.Z,0)::(.W,2*l3+76250533)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*l7+19062633)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*l11+4765658)::(.Z,0)::(.W,2*l13+1191416)::(.Z,0)::(.W,2*l15+297855)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*l19+74463)::(.O,1)::(.W,2*l21+18617)::(.O,1)::(.W,2*l23+4655)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*l27+1163)::(.O,1)::(.W,2*l29+292)::(.Z,0)::(.W,2*l31+74)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*l35+18)::(.Z,0)::(.W,2*l37+6)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*l41+1)::(.O,1)::(.W,0)::T

theorem dTwoPostPeelFixedLedgerShape {a f : Nat} {T U : List (TokL × Nat)}
    (H : H452LeftLedger 4 a T [2,3,1,3,1,0,2,0,0,2,1,1,2,2] f U) :
    ∃ (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat),
      postPeelO2Left ((f-3)/2) [] U = h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T) := by
  cases H with
  | cons b0 B0 A0 =>
    cases A0 with
    | cons b1 B1 A1 =>
      cases A1 with
      | cons b2 B2 A2 =>
        cases A2 with
        | cons b3 B3 A3 =>
          cases A3 with
          | cons b4 B4 A4 =>
            cases A4 with
            | cons b5 B5 A5 =>
              cases A5 with
              | cons b6 B6 A6 =>
                cases A6 with
                | cons b7 B7 A7 =>
                  cases A7 with
                  | cons b8 B8 A8 =>
                    cases A8 with
                    | cons b9 B9 A9 =>
                      cases A9 with
                      | cons b10 B10 A10 =>
                        cases A10 with
                        | cons b11 B11 A11 =>
                          cases A11 with
                          | cons b12 B12 A12 =>
                            cases A12 with
                            | cons b13 B13 A13 =>
                              cases A13
                              simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13
                              have E3 : 2*(((2*b13+3-2)-76250533)/2)+76250533=((2*b13+3-2)) := by omega
                              have E7 : 2*(((2*b12+3-2)-19062633)/2)+19062633=((2*b12+3-2)) := by omega
                              have E11 : 2*(((2*b11+3-1)-4765658)/2)+4765658=((2*b11+3-1)) := by omega
                              have E13 : 2*(((2*b10+3-1)+2-1191416)/2)+1191416=((2*b10+3-1)+2) := by omega
                              have E15 : 2*(((2*b9+3-2)+2-297855)/2)+297855=((2*b9+3-2)+2) := by omega
                              have E19 : 2*(((2*b8+3-0)-74463)/2)+74463=((2*b8+3-0)) := by omega
                              have E21 : 2*(((2*b7+3-0)+2-18617)/2)+18617=((2*b7+3-0)+2) := by omega
                              have E23 : 2*(((2*b6+3-2)+2-4655)/2)+4655=((2*b6+3-2)+2) := by omega
                              have E27 : 2*(((2*b5+3-0)-1163)/2)+1163=((2*b5+3-0)) := by omega
                              have E29 : 2*(((2*b4+3-1)+2-292)/2)+292=((2*b4+3-1)+2) := by omega
                              have E31 : 2*(((2*b3+3-3)+2-74)/2)+74=((2*b3+3-3)+2) := by omega
                              have E35 : 2*(((2*b2+3-1)-18)/2)+18=((2*b2+3-1)) := by omega
                              have E37 : 2*(((2*b1+3-3)+2-6)/2)+6=((2*b1+3-3)+2) := by omega
                              have E41 : 2*(((2*b0+3-2)-1)/2)+1=((2*b0+3-2)) := by omega
                              have W : 2*((2*b13+3-2-3)/2)+3=2*b13+3-2 := by omega
                              refine ⟨(((2*b13+3-2)-76250533)/2),(((2*b12+3-2)-19062633)/2),(((2*b11+3-1)-4765658)/2),(((2*b10+3-1)+2-1191416)/2),(((2*b9+3-2)+2-297855)/2),(((2*b8+3-0)-74463)/2),(((2*b7+3-0)+2-18617)/2),(((2*b6+3-2)+2-4655)/2),(((2*b5+3-0)-1163)/2),(((2*b4+3-1)+2-292)/2),(((2*b3+3-3)+2-74)/2),(((2*b2+3-1)-18)/2),(((2*b1+3-3)+2-6)/2),(((2*b0+3-2)-1)/2),?_⟩
                              simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,W,E3,E7,E11,E13,E15,E19,E21,E23,E27,E29,E31,E35,E37,E41]

#print axioms dTwoPostPeelFixedLedgerShape
end

section
theorem H452LeftLedger.split {s a b T U P Q}
    (H : H452LeftLedger s a T (P++Q) b U) :
    ∃ c V, H452LeftLedger s a T P c V ∧
      H452LeftLedger (P.foldl (fun j k => 4*(j-k)) s) c V Q b U := by
  induction P generalizing s a T with
  | nil => exact ⟨a,T,.nil _ _ _,H⟩
  | cons p P ih =>
    cases H with
    | cons x B R =>
      obtain ⟨c,V,Z,W⟩ := ih R
      exact ⟨c,V,.cons x B Z,W⟩

private theorem h452LeadingThreeSlope (j : Nat) :
    (List.replicate j 3).foldl (fun j k => 4*(j-k)) 4=4 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simpa only [List.replicate_succ,List.foldl_cons,show 4*(4-3)=4 by decide] using ih

private def h452PostBandFixedDigits : List Nat := [2,3,1,3,1,0,2,0,0,2,1,1,2,2]

private theorem h452PostBandDigitsSplit (j : Nat) :
    let D := List.replicate j 3++dTwoPostPeelFloor
    D.take (j+14)=List.replicate j 3++h452PostBandFixedDigits ∧
    D.drop (j+14)=List.replicate 352 0 ∧
    (D.take (j+14)).foldl (fun j k => 4*(j-k)) 4=305002136 := by
  let P := List.replicate j 3++h452PostBandFixedDigits
  have E : List.replicate j 3++dTwoPostPeelFloor=P++List.replicate 352 0 := by
    simp only [P,dTwoPostPeelFloor,h452PostBandFixedDigits,List.append_assoc]
  have L : P.length=j+14 := by simp [P,h452PostBandFixedDigits]
  have F : P.foldl (fun j k => 4*(j-k)) 4=305002136 := by
    dsimp only [P]
    rw [List.foldl_append,h452LeadingThreeSlope]
    decide +kernel
  dsimp only
  rw [E,←L,List.take_left,List.drop_left]
  exact ⟨rfl,rfl,F⟩

private theorem h452PostBandZeroLast (v c : Nat) (U : List Nat) :
    (v::dTwoPostPeelSlots (U++[c+2])).getLast?.getD 0=(c-3)/2 := by
  unfold dTwoPostPeelSlots
  rw [List.map_append]
  change ((v::U.map (fun x => (x-5)/2))++[(c+2-5)/2]).getLast?.getD 0=_
  rw [List.getLast?_concat]
  have E : c+2-5=c-3 := by omega
  rw [E]
  rfl

theorem h452PostBandHeadBudget (p : Nat) (R : List Nat) (N : R≠[])
    (B : ClockBudget 305002134 (p::R)) :
    p%2=1 ∧ 305002135≤p ∧ ClockBudget 1220008536 R := by
  cases R with
  | nil => exact (N rfl).elim
  | cons r R => exact B

#print axioms H452LeftLedger.split
#print axioms h452PostBandHeadBudget
end

section
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem h452MixedClockSweepZero (R : List Nat) : clockSweep 0 R=R := by
  induction R with
  | nil => rfl
  | cons a R ih => cases R <;> simp [clockSweep,ih]

/-- From the second marked tall cut through the fixed mixed band.
The witnessed prefix is refined to the exact left token frame,
so no auxiliary lower bounds on the thirteen new deposits or
on the old suffix are assumed. -/
theorem bH452PostPeelCutThroughMixedBand {n : Nat}
    (j a : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : A.length=j+366) (LR : R.length=2)
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (A++(4^(j+367)-dTwoPostPeelDef-1)::R)⟩) :
    ∃ (t a0 l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3 : Nat)
        (U : List (TokL × Nat)) (S : List Nat),
      n≤t ∧ S.length=353 ∧ H452LeftLedger 4 a T (List.replicate j 3) a0 U ∧
      MacroAt t (h452PostBandMixedResult l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
        ((.Z,0)::(.W,a0)::U) S) := by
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
  obtain ⟨t,c,y,Z,Q,W,Nt,LZ,LQ,Oy,D0,D1,Cpar,D2,BZ,DZ,Ledger,HZ⟩ :=
    bH452MarkedPrefixReserveDetail (j+14) a w 4 A R T (by omega) N OW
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
          cases F : f.1 with
          | nil => simp [F] at FL
          | cons r R =>
            have RLen : R.length=353 := by simp only [F,List.length_cons] at FL; omega
            have RN : R≠[] := by intro Z; simp [Z] at RLen
            change ClockBudget 305002134 f.1 at BC
            rw [F] at BC BF
            obtain ⟨O,Y,BR⟩ := h452PostBandHeadBudget r R RN BC
            let r3 := (r-305002135)/2
            have RH : 2*r3+305002135=r := by dsimp [r3]; omega
            have MX := bH452PostBandMixed l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
              ((.Z,0)::(.W,a0)::U) R BR (by
                simpa only [h452PostBandMixedLeft,oddRelayFeed,h452MixedClockSweepZero,RH] using BF)
            exact ⟨_,a0,l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41,r3,U,R,by omega,RLen,L0,MX⟩

#print axioms bH452PostPeelCutThroughMixedBand
end
