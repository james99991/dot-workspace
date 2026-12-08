section
set_option exponentiation.threshold 4096

def postPeelO2SpareDeposits (r : Nat) : Nat → List Nat → Prop
  | _,[] => True
  | p,q::qs =>
    postPeelO2Reserve qs.length+r*4^qs.length+1≤2*p+3 ∧
      postPeelO2SpareDeposits r q qs

/-- Preserve a residual reserve across every homogeneous pair.
Each old rail pays its exact six-unit bill, which when pulled back
to the final stack depth grows geometrically. -/
theorem dTwoPostPeelO2BudgetAndSpare (r p : Nat) (ps R : List Nat)
    (LR : 2≤R.length)
    (B : ClockBudget (postPeelO2Reserve ps.length+r*4^ps.length) R)
    (D : postPeelO2SpareDeposits r p ps) :
    postPeelO2Budget p ps R ∧ ClockBudget r (postPeelO2Result p ps R).1 := by
  induction ps generalizing p R with
  | nil => exact ⟨trivial,by simpa [postPeelO2Result,postPeelO2Reserve] using B⟩
  | cons q qs ih =>
    let k := postPeelO2Reserve qs.length+r*4^qs.length
    have D0 : postPeelO2Reserve (q::qs).length+r*4^(q::qs).length=6+4*k := by
      simp only [k,List.length_cons,postPeelO2Reserve,Nat.pow_succ,Nat.mul_add]
      rw [show r*(4^qs.length*4)=4*(r*4^qs.length) by ac_rfl]
      omega
    obtain ⟨HD,HQ⟩ := D
    rw [D0] at B
    have C := clockBudgetSweep 6 (4*k) R (by decide) B
    let V := (2*p+3)::clockSweep 6 R
    have BV : ClockBudget k V := by
      cases Z : clockSweep 6 R with
      | nil =>
        have L := clockSweep_length 6 R
        rw [Z] at L
        simp at L
        omega
      | cons h T =>
        rw [Z] at C
        dsimp only [V]; rw [Z]
        exact ⟨by omega,HD,C⟩
    have LV : 2≤V.length := by simp only [V,List.length_cons,clockSweep_length]; omega
    obtain ⟨A,S⟩ := ih q V LV BV HQ
    exact ⟨⟨clockBudgetMono (by omega) _ B,A⟩,S⟩

theorem dTwoPostPeelSpareDepositsFromDepth (r v w : Nat) (U : List Nat)
    (B : dTwoPostPeelDescGeo (r+2) (v::U)) :
    postPeelO2SpareDeposits r ((v-5)/2) (dTwoPostPeelSlots (U++[w])) := by
  induction U generalizing v with
  | nil =>
    obtain ⟨E,V,B0⟩ := B
    change postPeelO2Reserve 0+r*4^0+1≤2*((v-5)/2)+3 ∧ True
    simp only [postPeelO2Reserve,Nat.pow_zero,Nat.mul_one,Nat.zero_add]
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one] at V
    refine ⟨?_,trivial⟩
    by_cases H : 5≤v
    · have E' : 2*((v-5)/2)+3=v-2 := by omega
      rw [E']
      omega
    · omega
  | cons u U ih =>
    obtain ⟨E,V,B0⟩ := B
    let k := (dTwoPostPeelSlots (U++[w])).length
    change postPeelO2Reserve k+r*4^k+1≤2*((v-5)/2)+3 ∧
      postPeelO2SpareDeposits r ((u-5)/2) (dTwoPostPeelSlots (U++[w]))
    refine ⟨?_,ih u B0⟩
    have L : k=U.length+1 := by simp [k]
    change (r+2)*4^(U.length+1)+1≤v at V
    rw [←L] at V
    have G := postPeelO2ReserveClosed k
    rw [Nat.add_mul] at V
    have Z : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
    omega

/-- The extra reserve at the start of the zero band survives all
351 transfer pairs, minus precisely two. -/
theorem dTwoPostPeelBandSpare (r u v p q w : Nat) (U : List Nat)
    (B : dTwoPostPeelDescGeo (r+2) (u::v::U))
    (P0 : p%2=1) (PQ : (r+2)*4^((u::v::U).length+1)+1≤p) (Q : q%2=1) :
    let S := dTwoPostPeelSlots (U++[w])
    ClockBudget r (postPeelO2Result ((v-5)/2) S [u,p-10,q+40]).1 := by
  let S := dTwoPostPeelSlots (U++[w])
  have L : S.length=U.length+1 := by simp [S]
  let k := postPeelO2Reserve S.length+r*4^S.length
  have K : k+2=(r+2)*4^S.length := by
    have E := postPeelO2ReserveClosed S.length
    dsimp [k]
    rw [Nat.add_mul]
    omega
  have F : ClockBudget k [u,p-10,q+40] := by
    obtain ⟨Odd,N,B⟩ := B
    change (r+2)*4^(U.length+1)+1≤u at N
    rw [←L] at N
    have J : (u::v::U).length+1=S.length+2 := by simp only [List.length_cons,L]
    rw [J,Nat.pow_add,show (4:Nat)^2=16 by decide,←Nat.mul_assoc,←K] at PQ
    exact ⟨Odd,by omega,by omega,by omega,by change (q+40)%2=1; omega⟩
  exact (dTwoPostPeelO2BudgetAndSpare r ((v-5)/2) S [u,p-10,q+40] (by simp) F
    (dTwoPostPeelSpareDepositsFromDepth r v w U B.2.2)).2

/-- The bill on the old suffix through the sixteen measured mixed
cores, before accounting for newly inserted words. -/
theorem dTwoPostPeelMixedBill :
    ([(2,0),(4,0),(4,1),(2,3),(2,4),(4,4),(4,5),(2,6),
       (4,6),(2,7),(4,7),(4,8),(2,9),(2,10),(2,12),(4,13)] : List (Nat×Nat)).foldl
      (fun a (q,k) => a+q*4^k) 0 = 305002134 := by decide +kernel

#print axioms dTwoPostPeelO2BudgetAndSpare
#print axioms dTwoPostPeelSpareDepositsFromDepth
#print axioms dTwoPostPeelBandSpare
#print axioms dTwoPostPeelMixedBill
end

section
set_option exponentiation.threshold 4096
theorem bH452PostPeelZeroBandWithSpare {n : Nat}
    (r u v p q w : Nat) (A U : List Nat)
    (T : List (TokL × Nat)) (Z : A.reverse=u::v::U) (WO : w%2=1) (W : 5≤w)
    (RS : 4≤r+2)
    (B : ClockBudget (r+2) (A++((r+2)*4^A.length+1)::[p,q]))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,w)::T,oddRelayFeed (A++[1,p,q])⟩) :
    let S := dTwoPostPeelSlots (U++[w])
    let f := postPeelO2Result ((v-5)/2) S [u,p-10,q+40]
    ClockBudget r f.1 ∧ MacroAt (n+7*A.length+708+f.2)
      ⟨.mBR,postPeelO2Left ((((v-5)/2)::S).getLast?.getD 0) [] T,oddRelayFeed f.1⟩ := by
  obtain ⟨B0,BR⟩ := (dTwoFloorBudgetPrefix (r+2) A (((r+2)*4^A.length+1)::[p,q]) (by simp)).1 B
  have BZ := dTwoPostPeelReverseDeposit (r+2) A.reverse (by simpa only [List.reverse_reverse] using B0)
  rw [Z] at BZ
  obtain ⟨Po,Ps,Qo⟩ := BR.2.2
  change q%2=1 at Qo
  have LU : A.length=(u::v::U).length := by rw [←List.length_reverse (as:=A),Z]
  have PA : (r+2)*4^((u::v::U).length+1)+1≤p := by
    rw [←LU,Nat.pow_succ]
    have E : (r+2)*(4^A.length*4)=4*((r+2)*4^A.length) := by ac_rfl
    rwa [E]
  have B4 := clockBudgetReplaceMiddle 4 ((r+2)*4^A.length+1) (4*4^A.length+1)
    A [p,q] (by simp) (clockBudgetMono RS _ B) (by omega) (by omega)
  exact ⟨dTwoPostPeelBandSpare r u v p q w U BZ Po PA Qo,
    bH452PostPeelZeroBand u v p q w A U T Z WO W B4 H⟩

#print axioms bH452PostPeelZeroBandWithSpare
end

section
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem bH452PostPeelCutThroughZeroBandWithSpare {n : Nat}
    (j a : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : A.length=j+366) (LR : R.length=2)
    (V : ClockBudget 4 (A++(4*4^A.length+1)::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,
      oddRelayFeed (A++(4^(j+367)-dTwoPostPeelDef-1)::R)⟩) :
    ∃ (t z : Nat) (S : List Nat) (U : List (TokL × Nat)), n≤t ∧ S.length=354 ∧ ClockBudget 305002134 S ∧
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
  have Eslope : slope=305002134+2 := by decide +kernel
  rw [DX] at BZ
  change ClockBudget slope (Z++(slope*4^Z.length+1)::Q) at BZ
  rw [Eslope] at BZ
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
          obtain ⟨BC,BF⟩ := bH452PostPeelZeroBandWithSpare 305002134 u v p q (c+2) Z S W E (by omega) (by omega) (by decide) BZ HZ
          have KL : K.length=351 := by
            simp only [K,dTwoPostPeelSlots_length,List.length_append,List.length_cons,List.length_nil]
            rw [E,List.length_cons,List.length_cons,SZ] at Lrev
            omega
          have FZ : f.1.length=354 := by
            have B := (dTwoPostPeelRepeatClock ((v-5)/2) K [u,p-10,q+40] (by simp)).1
            simp only [List.length_cons,List.length_nil,KL] at B
            exact B
          exact ⟨_,_,f.1,W,by omega,FZ,BC,BF⟩


#print axioms bH452PostPeelCutThroughZeroBandWithSpare
end
