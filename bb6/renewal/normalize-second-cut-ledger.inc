private theorem h452MarkedExactSweepZero (R : List Nat) : clockSweep 0 R=R := by
  induction R with
  | nil => rfl
  | cons h R ih => cases R <;> simp [clockSweep,ih]
section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- A partial marked descent can leave a strict increase in the
available reserve. Subtract the completed siblings, not the
unpaid child: after leaving the first rail the reserve is
four times its previous value minus four times the digit. -/
theorem bH452MarkedPrefixReserveExact {n : Nat}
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
      MacroAt t ⟨.mBR,(.O,2)::(.W,b+2)::T',oddRelayFeed (A'++w'::R')⟩ := by
  induction l generalizing n a w slope A R T with
  | zero =>
    exact ⟨n,a,w,A,R,T,by omega,by omega,rfl,Ow,Nat.le_refl slope,Je,rfl,by exact Or.inl ⟨rfl,rfl⟩,BV,by omega,by simpa only [Nat.sub_self,Nat.mul_zero,h452MarkedExactSweepZero],rfl,H⟩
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
        obtain ⟨t,f,wf,F,Q,U,T0,LF,LQ,Of,JF,EF,PF,HF,BF,NW,RS,DF,Rf⟩ :=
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
        refine ⟨t,f,wf,F,Q,U,?_,?_,LQ.trans LS,Of,Nat.le_trans JS JF,EF,PF,?_,BF,?_,?_,DF,Rf⟩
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
#print axioms bH452MarkedPrefixReserveExact

end
section
/-- The deposited prefix has one rail per pair. The old packet
remains at the back and pays the exact cumulative sweep. -/
theorem h452PostPeelRepeatOldTail (a : Nat) (W R : List Nat) (N : R≠[]) :
    ∃ P, P.length=W.length ∧
      (postPeelO2Result a W R).1=P++clockSweep (postPeelO2Reserve W.length) R := by
  induction W generalizing a R with
  | nil => exact ⟨[],rfl,by simp [postPeelO2Result,postPeelO2Reserve,h452MarkedExactSweepZero]⟩
  | cons b W ih =>
    let S := clockSweep 6 R
    let V := (2*a+3)::S
    obtain ⟨P,L,E⟩ := ih b V (by simp [V])
    let k := postPeelO2Reserve W.length
    have NS : S≠[] := by
      intro J
      have K := clockSweep_length 6 R
      change S.length=_ at K
      rw [J] at K
      exact N (List.length_eq_zero_iff.mp K.symm)
    have Q : clockSweep k V=(2*a+3-k)::clockSweep (postPeelO2Reserve (b::W).length) R := by
      change clockSweep k ((2*a+3)::S)=_
      cases E' : S with
      | nil => exact (NS E').elim
      | cons h U =>
        have F : clockSweep k ((2*a+3)::h::U)=(2*a+3-k)::clockSweep (4*k) (h::U) := rfl
        rw [F,←E',show S=clockSweep 6 R from rfl,clockSweep_add]
        rfl
    refine ⟨P++[2*a+3-k],by simp [L],?_⟩
    change (postPeelO2Result b W V).1=(P++[2*a+3-k])++_
    rw [E,Q,List.append_assoc]
    rfl
#print axioms h452PostPeelRepeatOldTail
end
section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
/-- Under the second marked tall-cut guards, all 352 zero digits
and the 351-pair return corridor really execute. The earlier
fixed 2 digit doubles the minimum reserve; the old width is
large enough at the final left slot without imposing a stronger
premise on the donor. -/
theorem bH452PostPeelCutThroughZeroBandControl {n : Nat}
    (j a : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : A.length=j+366) (q₀ : Nat) (ER : R=[4*4^(j+367)+1,q₀])
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (A++(4^(j+367)-dTwoPostPeelDef-1)::R)⟩) :
    ∃ (t z q : Nat) (P : List Nat) (U : List (TokL × Nat)), n≤t ∧ P.length=352 ∧
      MacroAt t ⟨.mBR,postPeelO2Left z [] U,oddRelayFeed (P++[1220008542*4^352-1,q])⟩ := by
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
  obtain ⟨t,b,x,X,Y,U,Nt,LX,LY,Ox,C0,C1,Bpar,C2,BX,WX,SX,DX,HX⟩ :=
    bH452MarkedPrefixReserveExact (j+1) a w 4 A R T (by omega) N OW (by decide) (by decide) V H
  have FT := postPeelFirstTwo j
  rw [DG] at DX BX
  simp only [FT.1,FT.2] at DX BX
  have NY : Y≠[] := by intro Z; simp [Z,LR] at LY
  obtain ⟨t',c,y,Z,Q,W,Nt',LZ,LQ,Oy,D0,D1,Cpar,D2,BZ,WZ,SZtail,DZ,HZ⟩ :=
    bH452MarkedPrefixReserveExact 13 b x 8 X Y U (by omega) NY Ox (by decide) (by decide) BX HX
  have SZ : Z.length=352 := by omega
  have SQ : Q.length=2 := LQ.trans (LY.trans LR)
  have D6 : 6≤c+2 := by rcases D2 with ⟨_,Z⟩|⟨E,_⟩ <;> omega
  have CQ : c%2=1 := by
    rw [DX] at Cpar
    exact Cpar.trans (postPeelAfterTwoFacts (b%2)).1
  rw [DX] at DZ
  simp only [(postPeelAfterTwoFacts 0).2] at DZ
  have Zy : y=1 := by rw [←SZ] at DZ; exact dTwoPostPeelOnlyZeroDigits Z.length y DZ
  have EQ : Q=clockSweep (4*(w-1)) R := by
    rw [SZtail,SX,clockSweep_add,Zy]
    have E : 4*(w-x)+4*(x-1)=4*(w-1) := by omega
    rw [E]
  have PQ : Q=[1220008544*4^352+1,q₀+16*(4^(j+367)-76250534*4^353)] := by
    rw [EQ,ER]
    exact h452NormalizeBootstrapMiddleOfDeficit j q₀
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
          have Pv : p=1220008544*4^352+1 := by
            exact (List.cons.inj PQ).1
          obtain ⟨V,LV,EV⟩ := h452PostPeelRepeatOldTail ((v-5)/2) K [u,p-10,q+40] (by simp)
          have EC : postPeelO2Reserve K.length+2=2*4^351 := by
            rw [KL]
            exact postPeelO2ReserveClosed 351
          let k := postPeelO2Reserve K.length
          have EP : (p-10)-4*k=1220008542*4^352-1 := by
            have F : 4^352=4*4^351 := by decide +kernel
            change k+2=2*4^351 at EC
            rw [Pv,F]
            have H : 1≤(4:Nat)^351 := Nat.one_le_pow _ _ (by decide)
            omega
          change f.1=V++clockSweep k [u,p-10,q+40] at EV
          have EE : f.1=(V++[u-k])++[1220008542*4^352-1,q+40+16*k] := by
            rw [EV,←EP,List.append_assoc]
            simp only [clockSweep,List.singleton_append]
            rw [show 4*(4*k)=16*k by omega]
          change MacroAt (t'+7*Z.length+708+f.2)
            ⟨.mBR,postPeelO2Left ((((v-5)/2)::K).getLast?.getD 0) [] W,oddRelayFeed f.1⟩ at BF
          rw [EE] at BF
          exact ⟨_,_,_,_,W,by omega,by simp [LV,KL],BF⟩

#print axioms dTwoPostPeelOnlyZeroDigits
#print axioms bH452PostPeelCutThroughZeroBandControl
end
