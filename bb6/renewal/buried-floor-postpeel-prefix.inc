section
private theorem postPeelNextDigitBound (m w : Nat) :
    agedNextDigit m w≤3 ∧ (w%2=1 → agedNextDigit m w*4^m+1≤w) := by
  unfold agedNextDigit
  by_cases H3 : 3*4^m+1≤w
  · simp only [if_pos H3]; exact ⟨Nat.le_refl _,fun _ => H3⟩
  · by_cases H2 : 2*4^m+1≤w
    · simp only [if_neg H3,if_pos H2]; exact ⟨by decide,fun _ => H2⟩
    · by_cases H1 : 4^m+1≤w
      · simp only [if_neg H3,if_neg H2,if_pos H1,Nat.one_mul]; exact ⟨by decide,fun _ => H1⟩
      · simp only [if_neg H3,if_neg H2,if_neg H1,Nat.zero_mul,Nat.zero_add]
        exact ⟨by decide,by omega⟩


private theorem postPeelTallDescendList {n : Nat} (a b k : Nat) (R : List Nat) (T : List (TokL × Nat))
    (K : k≤3) (B : ClockBudget (4*k) R)
    (h : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed ((2*b+5)::R)⟩) :
    MacroAt (n+(k*coreCount (R.length-1)+tallChildOffset k))
      ⟨.mBR,(.O,2)::(.W,2*b+3-k+2)::tallChildSuffix a T k,oddRelayFeed (clockSweep (4*k) R)⟩ := by
  cases R with
  | nil => exact B.elim
  | cons c R =>
    simpa only [List.length_cons,Nat.add_sub_cancel] using bTallDescendByDigit a b c k R T K B h


private theorem postPeelSweepOlderLength (j : Nat) (A : List Nat) :
    (sweepOlderPrefix j A).length=A.length := by
  induction A generalizing j with
  | nil => rfl
  | cons a A ih => simp only [sweepOlderPrefix,List.length_cons,ih]

private theorem postPeelClockSweepMiddle (j b c : Nat) (A R : List Nat) :
    clockSweep j (A++b::c::R)=sweepOlderPrefix j A++
      (b-j*4^A.length)::clockSweep (4*(j*4^A.length)) (c::R) := by
  induction A generalizing j with
  | nil => simp only [sweepOlderPrefix,List.nil_append,List.length_nil,Nat.pow_zero,Nat.mul_one,clockSweep]
  | cons a A ih =>
    have E : clockSweep j ((a::A)++b::c::R)=(a-j)::clockSweep (4*j) (A++b::c::R) := by
      cases A <;> rfl
    rw [E,ih]
    simp only [sweepOlderPrefix,List.length_cons,Nat.pow_succ,List.cons_append]
    rw [show j*(4^A.length*4)=(4*j)*4^A.length by ac_rfl]

end
section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- A partial marked descent can leave a strict increase in the
available reserve. Subtract the completed siblings, not the
unpaid child: after leaving the first rail the reserve is
four times its previous value minus four times the digit. -/
theorem bH452MarkedPrefixReserve {n : Nat}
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
      MacroAt t ⟨.mBR,(.O,2)::(.W,b+2)::T',oddRelayFeed (A'++w'::R')⟩ := by
  induction l generalizing n a w slope A R T with
  | zero =>
    exact ⟨n,a,w,A,R,T,by omega,by omega,rfl,Ow,Nat.le_refl slope,Je,rfl,by exact Or.inl ⟨rfl,rfl⟩,BV,rfl,H⟩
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
        obtain ⟨t,f,wf,F,Q,U,T0,LF,LQ,Of,JF,EF,PF,HF,BF,DF,Rf⟩ :=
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
        rw [LA] at JF EF BF DF
        refine ⟨t,f,wf,F,Q,U,?_,?_,LQ.trans LS,Of,Nat.le_trans JS JF,EF,PF,?_,BF,DF,Rf⟩
        · dsimp [n'] at T0
          omega
        · rw [LA] at LF
          simp only [List.length_cons]
          omega
        · exact Or.inr ⟨by rcases HF with ⟨G,_⟩|⟨G,_⟩ <;> omega,by omega⟩

#print axioms bH452MarkedPrefixReserve
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def postPeelAfterTwo : List Nat :=
    [3,1,3,1,0,2,0,0,2,1,1,2,2]++List.replicate 352 0

private theorem postPeelFirstTwo (j : Nat) :
    let D := List.replicate j 3++dTwoPostPeelFloor
    (D.take (j+1)).foldl (fun j k => 4*(j-k)) 4=8 ∧
    D.drop (j+1)=postPeelAfterTwo := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    simpa only [List.replicate_succ,List.cons_append,List.take_succ_cons,List.drop_succ_cons,
      List.foldl_cons,show 4*(4-3)=4 by decide] using ih

private theorem postPeelAfterTwoFacts (p : Nat) :
    (postPeelAfterTwo.take 13).foldl (fun _ k => (3-k)%2) p=1 ∧
    postPeelAfterTwo.drop 13=List.replicate 352 0 := by
  constructor
  · rfl
  · decide +kernel

theorem dTwoPostPeelOnlyZeroDigits (l w : Nat)
    (H : agedTallDigits l w=(List.replicate l 0,1)) : w=1 := by
  induction l generalizing w with
  | zero => exact (congrArg Prod.snd H)
  | succ l ih =>
    let k := agedNextDigit (l+1) w
    have H' : (k::(agedTallDigits l (w-k*4^(l+1))).1,
      (agedTallDigits l (w-k*4^(l+1))).2)=(0::List.replicate l 0,1) := H
    have E := congrArg Prod.fst H'
    simp only [List.cons.injEq] at E
    have F := congrArg Prod.snd H'
    have G : agedTallDigits l (w-k*4^(l+1))=(List.replicate l 0,1) :=
      Prod.ext E.2 F
    have V := ih _ G
    simpa only [E.1,Nat.zero_mul,Nat.sub_zero] using V

/-- Under the second marked tall-cut guards, all 352 zero digits
and the 351-pair return corridor really execute. The earlier
fixed 2 digit doubles the minimum reserve; the old width is
large enough at the final left slot without imposing a stronger
premise on the donor. -/
theorem bH452PostPeelCutThroughZeroBand {n : Nat}
    (j a : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : A.length=j+366) (LR : R.length=2)
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (A++(4^(j+367)-dTwoPostPeelDef-1)::R)⟩) :
    ∃ (t z : Nat) (S : List Nat) (U : List (TokL × Nat)), n≤t ∧ S.length=354 ∧
      MacroAt t ⟨.mBR,postPeelO2Left z [] U,oddRelayFeed S⟩ := by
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
  obtain ⟨t,b,x,X,Y,U,Nt,LX,LY,Ox,C0,C1,Bpar,C2,BX,DX,HX⟩ :=
    bH452MarkedPrefixReserve (j+1) a w 4 A R T (by omega) N OW (by decide) (by decide) V H
  have FT := postPeelFirstTwo j
  rw [DG] at DX BX
  simp only [FT.1,FT.2] at DX BX
  have NY : Y≠[] := by intro Z; simp [Z,LR] at LY
  obtain ⟨t',c,y,Z,Q,W,Nt',LZ,LQ,Oy,D0,D1,Cpar,D2,BZ,DZ,HZ⟩ :=
    bH452MarkedPrefixReserve 13 b x 8 X Y U (by omega) NY Ox (by decide) (by decide) BX HX
  have SZ : Z.length=352 := by omega
  have SQ : Q.length=2 := LQ.trans (LY.trans LR)
  have D6 : 6≤c+2 := by rcases D2 with ⟨_,Z⟩|⟨E,_⟩ <;> omega
  have CQ : c%2=1 := by
    rw [DX] at Cpar
    exact Cpar.trans (postPeelAfterTwoFacts (b%2)).1
  rw [DX] at DZ
  simp only [(postPeelAfterTwoFacts 0).2] at DZ
  have Zy : y=1 := by rw [←SZ] at DZ; exact dTwoPostPeelOnlyZeroDigits Z.length y DZ
  let slope := (postPeelAfterTwo.take 13).foldl (fun j k => 4*(j-k)) 8
  have Bslow : 4≤slope := by decide +kernel
  rw [DX] at BZ
  change ClockBudget slope (Z++(slope*4^Z.length+1)::Q) at BZ
  have B4 : ClockBudget 4 (Z++(4*4^Z.length+1)::Q) :=
    clockBudgetReplaceMiddle 4 (slope*4^Z.length+1) (4*4^Z.length+1) Z Q
      (by intro Z; simp [Z] at SQ) (clockBudgetMono Bslow _ BZ) (by omega) (by omega)
  have Lrev := List.length_reverse (as:=Z)
  cases E : Z.reverse with
  | nil => simp [E,SZ] at Lrev
  | cons u S =>
    cases E' : S with
    | nil => simp [E,E',SZ] at Lrev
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
          let K := dTwoPostPeelSlots (S++[c+2])
          let f := postPeelO2Result ((v-5)/2) K [u,p-10,q+40]
          have BF := bH452PostPeelZeroBand u v p q (c+2) Z S W E (by omega) (by omega) B4 HZ
          have KL : K.length=351 := by
            simp only [K,dTwoPostPeelSlots_length,List.length_append,List.length_cons,List.length_nil]
            rw [E,List.length_cons,List.length_cons,SZ] at Lrev
            omega
          have FZ : f.1.length=354 := by
            have B := (dTwoPostPeelRepeatClock ((v-5)/2) K [u,p-10,q+40] (by simp)).1
            simp only [List.length_cons,List.length_nil,KL] at B
            exact B
          exact ⟨_,_,f.1,W,by omega,FZ,BF⟩

#print axioms dTwoPostPeelOnlyZeroDigits
#print axioms bH452PostPeelCutThroughZeroBand
end
