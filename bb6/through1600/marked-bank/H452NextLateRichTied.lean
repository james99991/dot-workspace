import H452NextGapRichBankTied
import H452NextLateFrontTied
import H452MarkedSuffixSpend
import H452NextLateTailDrift
import H452NextLateOrdinaryCredits
import H452NextLateFrame
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

private theorem h452SplitLastFour (A : List Nat) (L : 4≤A.length) :
    ∃ (F : List Nat) (t u v w : Nat), A=F++[t,u,v,w] := by
  rcases List.eq_nil_or_concat A with H | ⟨A,w,E⟩
  · simp [H] at L
  rw [List.concat_eq_append] at E
  have K := congrArg List.length E
  simp only [List.length_append,List.length_cons,List.length_nil] at K
  rcases List.eq_nil_or_concat A with H | ⟨A,v,E1⟩
  · simp [H] at K; omega
  rw [List.concat_eq_append] at E1
  have K1 := congrArg List.length E1
  simp only [List.length_append,List.length_cons,List.length_nil] at K1
  rcases List.eq_nil_or_concat A with H | ⟨A,u,E2⟩
  · simp [H] at K1; omega
  rw [List.concat_eq_append] at E2
  have K2 := congrArg List.length E2
  simp only [List.length_append,List.length_cons,List.length_nil] at K2
  rcases List.eq_nil_or_concat A with H | ⟨F,t,E3⟩
  · simp [H] at K2; omega
  rw [List.concat_eq_append] at E3
  exact ⟨F,t,u,v,w,by simp only [E,E1,E2,E3,List.append_assoc,List.cons_append,List.nil_append]⟩

def H452MarkedExposedPhysicalRead (j : Nat) (U : List Nat) (T : List (TokL × Nat)) : Prop :=
  ∀ i : Nat, i<15 → (h452StoredPhysicalWidths T)[362-i]?=
    some (2*U[364-i]?.getD 0+4-48*4^(j+i))

def H452LateFundedRichReturn (n j x y g l : Nat) (Raw Source : List Nat) : Prop :=
    ∃ (m h : Nat) (T : List (TokL × Nat)), n<m ∧
      MacroAt m ⟨.mEL,(.O,2)::(.W,2*h)::T,
        [(.W,1),(.O,1),(.W,4^(j+366)-1),(.O,1),(.W,9)]⟩ ∧
      H452MarkedFrontBankRead j x y Raw ((.O,2)::(.W,2*h)::T) ∧
      3000000*4^(j+360)≤2*h+1 ∧
      ∃ (e u v w : Nat) (U W : List Nat) (Y : H452Normalize33Tape),
        n<e ∧ e<m ∧ U.length=j+366 ∧ H452GapStripIndexed j Raw U ∧
        H452StripRenewalFunding j U ∧ W.length=j-2 ∧ Y.R.length+1=363 ∧
        MacroAt e (h452Normalize33Frame Y W [(.O,1)]) ∧ H452LateDonorReadout Y W u v w h T ∧
        H452LateDeepDonorReads j Source Y W ∧ H452LateShallowDonorReads g l u v w Source ∧
        H452MarkedExposedPhysicalRead j U ((.O,2)::(.W,2*h)::T) ∧
        H452StripRawExposedLower j Source Raw U

/-- This final bridge needs only inequalities on the very strip witness
transported by the machine proof. Right and left data cannot be picked
from different prepared tapes. -/
theorem bH452LateFromFundedRichTiedStrip {n : Nat}
    (j x y g l : Nat) (Raw Source : List Nat) (J : 17≤j)
    (At : H452AfterLongGapRichBankTied n j x y g l Raw Source)
    (Funding : ∀ U, U.length=j+366 → H452GapStripIndexed j Raw U →
      H452StripRawTailReads j Source U → H452StripRawExposedPays j Source U →
      H452StripRawTailPays j g l Source U → H452StripRenewalFunding j U) :
    H452LateFundedRichReturn n j x y g l Raw Source := by
  obtain ⟨m,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,X,U,T,
    MN,XL,XM,LU,Indexed,RawTail,RawRight,RawLower,RawLeft,Tail,A0,A1,A2,Read,B0,_,Term,At⟩ := At
  have Fund := Funding U LU Indexed RawTail RawRight RawLeft
  let V := [2*v13+1,2*v12+1,2*v11+1,2*v10+1,2*v9+1,2*v8+1,2*v7+1,2*v6+1,
    2*v5+1,2*v4+1,2*v3+1,2*v2+1,2*v1+1,2*v0+1,2*v17+1]
  let R := clockSweep 3074958752 X
  have RL : R.length=348 := (clockSweep_length _ _).trans XL
  have RO (i : Nat) (I : i<V.length) : V[i]%2=1 := by
    have L : V.length=15 := rfl
    have S : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨
        i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
    rcases S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [V,List.getElem_cons_succ,List.getElem_cons_zero] <;> omega
  have Read0 (i : Nat) (I : i<15) :
      V[i]?.getD 0+1=2*U[364-i]?.getD 0+4-4*4^i := Read i I
  obtain ⟨BR,RF⟩ := h452TiedStripPaysRight j U V R J LU rfl RL B0 RO Read0 Term Fund
  have VP : 6≤v13 := by
    have E : (192*4^(j-1)-4)+1≤2*v13+1 := BR.2.1
    have P := Nat.one_le_pow (j-1) (4:Nat) (by decide)
    omega
  let b := U[365]?.getD 0
  let c := U[366]?.getD 0
  let d := U[367]?.getD 0
  let e := U[368]?.getD 0
  have J0 : 4≤(U.drop 369).length := by simp only [List.length_drop,LU]; omega
  obtain ⟨F,t,u,v,w,UF⟩ := h452SplitLastFour (U.drop 369) J0
  obtain ⟨H0,H1,H2,H3⟩ := Fund.2.2.2 F t u v w UF
  let S := F++[t,u,v]
  have SH : S.length+4=j := by
    have E := congrArg List.length UF
    simp only [List.length_drop,LU,List.length_append,List.length_cons,List.length_nil] at E
    simp only [S,List.length_append,List.length_cons,List.length_nil]
    omega
  have Layout : U.drop 365=(b::c::d::e::S)++[(w+1)-1] := by
    rw [List.drop_eq_getElem_cons (by omega : 365<U.length),
      List.drop_eq_getElem_cons (by omega : 366<U.length),
      List.drop_eq_getElem_cons (by omega : 367<U.length),
      List.drop_eq_getElem_cons (by omega : 368<U.length),UF]
    simp only [b,c,d,e,S,List.getElem?_eq_getElem (by omega : 365<U.length),
      List.getElem?_eq_getElem (by omega : 366<U.length),
      List.getElem?_eq_getElem (by omega : 367<U.length),
      List.getElem?_eq_getElem (by omega : 368<U.length),Option.getD_some,
      Nat.add_sub_cancel,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append]
  let RR := [2*v12+1,2*v11+1,2*v10+1,2*v9+1,2*v8+1,2*v7+1,2*v6+1,2*v5+1,2*v4+1,2*v3+1,
      2*v2+1,2*v1+1,2*v0+1,2*v17+1]++R
  let Y : H452Normalize33Tape := ⟨v14-1,v15-1,v16-1,e+1,v13-6,RR⟩
  let F' := F.map (·+1)
  let W := F'++[t+1,u+1,v+1,w+1,0]
  have WE : (S.map (fun v => v+1)++[w+1,0])=W := by
    simp only [W,F',S,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append]
  have WL : W.length=j-2 := by
    rw [←WE]
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega
  have YE : Y.a=b-1 ∧ Y.b=c ∧ Y.c=d ∧ Y.d=e+1 := by
    simp only [Y,b,c,d,A0,A1,A2,Nat.add_sub_cancel,and_self]
  have V14 : 1≤v14 := by simpa only [A0,show 365+0=365 by decide] using Fund.2.1 0 (by omega)
  have Ti : T=(.Z,1)::(.W,2*e+3)::(.Z,1)::h452PostBandTurnStack (U.drop 369) [(.W,1),(.O,1)] := by
    rw [Tail,List.drop_eq_getElem_cons (by omega : 368<U.length)]
    simp only [e,List.getElem?_eq_getElem (by omega : 368<U.length),Option.getD_some,
      h452PostBandTurnStack,List.foldr_cons]
  have AtY : MacroAt m (h452Normalize33Frame Y W [(.O,1)]) := by
    have F := h452LateGapFrameExact v14 v15 v16 e v13 (U.drop 369) RR V14
       (by rw [A1]; omega) (by rw [A2]; omega) VP
    have E : ((U.drop 369).map (fun v => v+1)++[0])=W := by
      simp only [UF,W,F',List.map_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append,List.nil_append]
    change MacroAt m (h452Normalize33Frame ⟨v14-1,v15-1,v16-1,e+1,v13-6,RR⟩ W [(.O,1)])
    rw [←E,F,←Ti]
    exact At
  have RD : 2*Y.p+13=2*v13+1 := by dsimp only [Y]; omega
  have RY : (2*Y.p+13)::Y.R=V++R := by simp only [RD,Y,V,RR,List.cons_append]
  have LL : Y.R.length+1=363 := by simp only [Y,RR,RL,List.length_append,List.length_cons,List.length_nil]
  have NY : Y.R≠[] := by intro I; simp [I] at LL
  have BR0 : ClockBudget (192*4^(W.length+1)-4) ((2*Y.p+13)::Y.R) := by
    rw [RY,WL,show j-2+1=j-1 by omega]
    exact BR
  have RF0 : 4^(Y.R.length+1)+16*4^(Y.R.length+1+(W.length+1))+2≤Y.R.getLast?.getD 0+1 := by
    have E : ((2*Y.p+13)::Y.R).getLast?=Y.R.getLast? := List.getLast?_cons_of_ne_nil NY
    rw [←E,RY,LL,WL,show j-2+1=j-1 by omega]
    exact RF
  obtain ⟨P,Pay⟩ := h452TiedStripPaysLeft j b c d e (w+1) U S J LU SH Layout Fund
  have P0 : h452Normalize33LeftPaid Y.a Y.b Y.c Y.d W := by
    simpa only [WE,YE.1,YE.2.1,YE.2.2.1,YE.2.2.2] using P
  have Pay0 (i : Nat) (I : i<(h452Normalize33Writes Y.a Y.b Y.c Y.d W).reverse.length) :
      (h452Normalize33Writes Y.a Y.b Y.c Y.d W).reverse[i]%2=1 ∧
      192*4^(i+1)-3≤(h452Normalize33Writes Y.a Y.b Y.c Y.d W).reverse[i] := by
    simpa only [WE,YE.1,YE.2.1,YE.2.2.1,YE.2.2.2] using Pay i
      (by simpa only [WE,YE.1,YE.2.1,YE.2.2.1,YE.2.2.2] using I)
  obtain ⟨k,h,L,Time,OH,OL,Result⟩ := bH452LateFundedFrameThroughAllRounds Y F' (t+1) (u+1) (v+1) (w+1)
    (by omega) (by omega) (by omega) (by omega) NY P0 BR0 Pay0 RF0 AtY
  have ProtectedDebit : H452LateDeepDonorReads j Source Y W := by
    intro q low high
    have BN : V++R≠[] := by simp [V]
    have F := h452MarkedDonorRetainedReadout j b c d e (w+1) q U S Source (V++R) J LU SH Layout
      Fund.2 RawTail low high BN BR Pay
    simpa only [WE,YE.1,YE.2.1,YE.2.2.1,YE.2.2.2,RY] using F
  have ExposedDebit : H452LateExposedDonorReads j U Y W := by
    intro i I
    let D := (h452Normalize33Writes Y.a Y.b Y.c Y.d W).reverse
    have LD : D.length=j-2 := by
      have WLen (a b c d : Nat) (A : List Nat) : (h452Normalize33Writes a b c d A).length=A.length := by
        induction A generalizing a b c d with
        | nil => rfl
        | cons h A ih => simp only [h452Normalize33Writes,List.length_cons,ih]
      simp only [D,List.length_reverse,WLen,WL]
    have BRs : ClockBudget (192*4^(D.length+1)-4) (V++R) := by
      rw [LD,show j-2+1=j-1 by omega]
      exact BR
    have Out := h452ExposedPhysicalDonorReadout j i D V R U (by omega) LD rfl
      (by intro Z; simp [Z] at RL) I BRs Pay0 (Read0 i I) (Fund.1 i I)
    simpa only [D,RY] using Out
  let D := (h452Normalize33Writes Y.a Y.b Y.c Y.d W).reverse
  let R' := (2*Y.p+13)::Y.R
  have LD : D.length=j-2 := by
    have WLen (a b c d : Nat) (A : List Nat) : (h452Normalize33Writes a b c d A).length=A.length := by
      induction A generalizing a b c d with
      | nil => rfl
      | cons h A ih => simp only [h452Normalize33Writes,List.length_cons,ih]
    simp only [D,List.length_reverse,WLen,WL]
  have LR' : R'.length=363 := by simp only [R',List.length_cons,LL]
  have NR' : R'≠[] := by simp [R']
  have BK : ClockBudget (192*4^(D.length+1)-4) R' := by
    rw [LD]
    simpa only [WL] using BR0
  have XL' : V.length=15 := rfl
  have Front : H452MarkedFrontBankRead j x y Raw ((.O,2)::(.W,2*h)::L) := by
    intro i I
    have C := h452LateDonorColumnPhysical D R' NR' BK Pay0 (D.length+(15+i)) (by omega)
    simp only [show D.length+R'.length-2-(D.length+(15+i))=346-i by omega,
      show ¬D.length+(15+i)<D.length by omega,ite_false,Nat.add_sub_cancel_left] at C
    have XJ : i+1<X.length := by omega
    have XJ' : i<(clockSweep 3074958752 X).length := by rw [clockSweep_length]; omega
    have XV := XM.1 i I
    rw [List.getElem?_eq_getElem (by omega : i<X.length),Option.getD_some] at XV
    have Sweep : (clockSweep 3074958752 X)[i]?.getD 0=h452GapKnownWidth j x y Raw i-3074958752*4^i := by
      rw [List.getElem?_eq_getElem XJ',Option.getD_some,h452LateSweepNonlastRead _ _ _ XJ,XV]
    have Read : R'[15+i]?.getD 0=h452GapKnownWidth j x y Raw i-3074958752*4^i := by
      change ((2*Y.p+13)::Y.R)[15+i]?.getD 0=_
      rw [RY,List.getElem?_append_right (by omega : V.length≤15+i),XL',
        show 15+i-15=i by omega]
      exact Sweep
    rw [Read] at C
    change 2*(h452LateDonorOutColumns Y W)[346-i]?.getD 0+2=
      h452GapKnownWidth j x y Raw i-3074958752*4^i+1-(192*4^(D.length+1)-4)*4^(15+i) at C
    rw [LD,show j-2+1=j-1 by omega] at C
    have C' : 2*(h452LateDonorOutColumns Y W)[346-i]?.getD 0+2=h452LateBankPhysical j x y Raw i := C
    have NL : (h452LateDonorOutColumns Y W).length=D.length+R'.length-1 := by
      simp only [h452LateDonorOutColumns,h452LateDebitWithCreditLength,List.length_drop,List.length_map,
        List.length_reverse,List.length_append,clockSweep_length,h452SweepOlderPrefixLength,h452LateAgeLength,D,R']
    have A : 346-i<(h452LateDonorOutColumns Y W).length := by omega
    rw [h452LateDonorPhysicalTape Y W (u+1) (v+1) (w+1) h L ⟨OH,OL⟩]
    unfold h452LateDonorPhysicalWidths
    rw [show 347-i=(346-i)+1 by omega,List.getElem?_cons_succ,List.getElem?_append_left (by simpa using A),
      List.getElem?_eq_getElem (by simpa using A),List.getElem_map]
    rw [List.getElem?_eq_getElem A,Option.getD_some] at C'
    exact congrArg some C'
  have HeadFund : 3000000*4^(j+360)≤2*h+1 := by
    have RT : 4^R'.length+16*4^(R'.length+(D.length+1))+2≤R'.getLast?.getD 0+1 := by
      have E : R'.getLast?.getD 0=Y.R.getLast?.getD 0 := by
        change ((2*Y.p+13)::Y.R).getLast?.getD 0=_
        rw [List.getLast?_cons_of_ne_nil NY]
      rw [E,LD]
      simpa only [R',List.length_cons,WL] using RF0
    have B := h452LateDonorHeadPhysical D R' NR' BK RT
    have H : h=( (sweepOlderPrefix 252 (h452Normalize33Age 0 D)++
      clockSweep (64*4^(D.length+1)-4) R').getLast?.getD 0-3)/2+1-
      64*4^(sweepOlderPrefix 252 (h452Normalize33Age 0 D)++clockSweep (64*4^(D.length+1)-4) R').length := by
      have Z : D.length=W.length := LD.trans WL.symm
      simpa only [Z,D,R'] using OH
    dsimp only at B
    rw [←H,LR',LD,show 363+(j-2)+1=(j+360)+2 by omega,Nat.pow_add,show (4:Nat)^2=16 by decide] at B
    have E : R'.getLast?.getD 0≥X[347]?.getD 0 := by
      have XN : X≠[] := by intro Z; simp [Z] at XL
      have EN := clockSweep_length 3074958752 X
      have RN : R≠[] := by intro Empty; simp [Empty] at RL
      have L0 : (V++R).getLast?=R.getLast? := by
        rw [List.getLast?_append]
        cases G : R.getLast? with
        | none => exact (RN (List.getLast?_eq_none_iff.mp G)).elim
        | some a => rfl
      have X0 : X.getLast?.getD 0=X[347]?.getD 0 := by
        rw [List.getLast?_eq_getElem?,XL]
      change ((2*Y.p+13)::Y.R).getLast?.getD 0≥_
      rw [RY,L0]
      rw [←X0]
      dsimp only [R]
      rw [dTwoFloorSweepLast]
      cases S : X.getLast? with
      | none => exact (XN (List.getLast?_eq_none_iff.mp S)).elim
      | some v => simp [S]
    have Qmin : (4:Nat)^377≤4^(j+360) := Nat.pow_le_pow_right (by decide) (by omega)
    have Cmin : (4:Nat)^363+25232896≤4^377 := by decide +kernel
    have XM0 := XM.2
    omega
  have Expo : H452MarkedExposedPhysicalRead j U ((.O,2)::(.W,2*h)::L) := by
    intro i I
    have Read := ExposedDebit i I
    change 2*(h452LateDonorOutColumns Y W)[R'.length-2-i]?.getD 0+2=
      2*U[364-i]?.getD 0+4-48*4^(j+i) at Read
    rw [LR',show (363:Nat)-2=361 by decide] at Read
    have NL : (h452LateDonorOutColumns Y W).length=D.length+R'.length-1 := by
      simp only [h452LateDonorOutColumns,h452LateDebitWithCreditLength,List.length_drop,List.length_map,
        List.length_reverse,List.length_append,clockSweep_length,h452SweepOlderPrefixLength,h452LateAgeLength,D,R']
    have A : 361-i<(h452LateDonorOutColumns Y W).length := by omega
    rw [h452LateDonorPhysicalTape Y W (u+1) (v+1) (w+1) h L ⟨OH,OL⟩]
    unfold h452LateDonorPhysicalWidths
    rw [show 362-i=(361-i)+1 by omega,List.getElem?_cons_succ,List.getElem?_append_left (by simpa using A),
      List.getElem?_eq_getElem (by simpa using A),List.getElem_map]
    rw [List.getElem?_eq_getElem A,Option.getD_some] at Read
    exact congrArg some Read
  refine ⟨k,h,L,by omega,?_,Front,HeadFund,
    m,u+1,v+1,w+1,U,W,Y,MN,Time,LU,Indexed,Fund,WL,LL,AtY,⟨OH,OL⟩,ProtectedDebit,
      h452MarkedDonorShallowAnchors j g l t u v w U F Source J LU UF Fund.2 RawTail RawLeft,Expo,RawLower⟩
  have Rfinal : (1024:Nat)*4^(W.length+Y.R.length+1)=4^(j+366) := by
    rw [show (1024:Nat)=4^5 by decide,←Nat.pow_add,
      show 5+(W.length+Y.R.length+1)=j+366 by omega]
  rwa [Rfinal] at Result

/-- One complete marked repair, paid entirely from explicit raw
    source checks on the actual D2 input. No existential repair tape
    is supplied as a separate hypothesis. The next donor's continued
    eligibility remains a separate statement. -/
theorem bH452LateFromRawFundedRichTiedStrip {n : Nat}
    (j x y g l : Nat) (Raw Source : List Nat) (J : 17≤j)
    (At : H452AfterLongGapRichBankTied n j x y g l Raw Source)
    (Bottom : 12≤l)
    (Pay : ∀ q : Nat, 11≤q → q≤j+12 → 96*4^q-1≤Source[q-1]?.getD 0) :
    H452LateFundedRichReturn n j x y g l Raw Source := by
  apply bH452LateFromFundedRichTiedStrip j x y g l Raw Source J At
  intro U LU Old Tail Right Left
  exact ⟨Right (fun i I => Pay (j+i) (by omega) (by omega)),
    Left.2 Bottom (fun q L H => Pay q L (by omega))⟩

theorem bH452LateFromPhysicalFundedRichTiedStrip {n : Nat}
    (j x y g l : Nat) (Raw R : List Nat) (J : 17≤j) (LR : R.length=j+12)
    (At : H452AfterLongGapRichBankTied n j x y g l Raw (R.reverse.map (fun v => 2*v-1)))
    (Bottom : 70≤44*4^0+2*l+2)
    (Pay : ∀ (i : Nat) (I : i<R.reverse.length), 10≤i →
      h452QuarterCredit 17 (i+4) (44*4^(i+2)+2*R.reverse[i]+2)) :
    H452LateFundedRichReturn n j x y g l Raw (R.reverse.map (fun v => 2*v-1)) := by
  apply bH452LateFromRawFundedRichTiedStrip j x y g l Raw _ J At
  · simp only [Nat.pow_zero,Nat.mul_one] at Bottom
    omega
  · exact h452WholeRawFundingOfQuarters j R J LR Pay

/-- A single complete return from the original marked D2 machine
    configuration, with all repair guards pulled back to that input.
    This is not a blank-prefix reachability or closure theorem. -/
theorem bH452MarkedD2CompleteRichReturn {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 67109090≤44*4^1+2*g+2) (Floor : 70≤44*4^0+2*l+2)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 16*4^(j+360)≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 10≤i →
      h452QuarterCredit 17 (i+4) (44*4^(i+2)+2*R.reverse[i]+2))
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
    H452LateFundedRichReturn n j x y g l ((y::L).reverse.map (fun v => 2*v-1)) (R.reverse.map (fun v => 2*v-1)) := by
  have B : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i →
      h452QuarterCredit 15 (i+4) (44*4^(i+2)+2*R.reverse[i]+2) := by
    intro i I M
    have H := Deep i I (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 15≤17)) H
  apply bH452LateFromPhysicalFundedRichTiedStrip j x y g l _ R J LR _ Floor Deep
  exact bH452GuardedD2ThroughLongGapRichBankTied j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y G (by omega) Mark YP B Bottom Older Head H

#print axioms bH452LateFromFundedRichTiedStrip
#print axioms bH452LateFromRawFundedRichTiedStrip
#print axioms bH452LateFromPhysicalFundedRichTiedStrip
#print axioms bH452MarkedD2CompleteRichReturn
end BB6.H452



