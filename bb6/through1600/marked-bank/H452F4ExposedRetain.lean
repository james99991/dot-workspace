import H452F4PhysicalBank
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- Conserved source reserve along both exposed banks. This retains the
actual lower bound instead of reducing it to a true/false payment. -/
def H452StripRawExposedLower (j : Nat) (P Q U : List Nat) : Prop :=
  ∀ i : Nat, i<15 →
    (if i<13 then P[j+i-1]?.getD 0-(48*4^(j+i)-1)
     else Q[i-13]?.getD 0-(64*4^(j+i)+1)) ≤ 2*U[364-i]?.getD 0+2

theorem bH452LaterD2ThroughSecondBankQuarterRawRich {n : Nat} {WirePay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop} 
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 33554456≤g) (F : 10≤l)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (PRaw : h452UniformDeposit 192 67108864 (R.reverse.map (fun v => 2*v-1)))
    (QRaw :
      let Q := 4^(U.length+6)
      let P := 4^(U.length+1)
      dTwoFloorDepositBudget (64*4^(j+13)-28)
        ((((256*Q+x+1)::y::L).reverse.map (fun v => 2*v-1))++
          [262144*P-27,9437184*P-319,29360128*P-34803,251658240*P-881251]))
    (Broad :
      let Q := 4^(U.length+6)
      let P := 4^(U.length+1)
      let A := ((((256*Q+x+1)::y::L).reverse.map (fun v => 2*v-1))++
          [262144*P-27,9437184*P-319,29360128*P-34803,251658240*P-881251])
      ∀ (k : Nat) (I : k<A.length), 4≤k → k≤347 → 64*4^(j+13+k)+7≤A[k])
    (PWide : let P := R.reverse.map (fun v => 2*v-1)
      ∀ (i : Nat) (I : i<P.length), 11≤i → 256*4^i-1≤P[i])
    (QWide : let T := 256*4^(U.length+6)+x+1
      let S := ((T::y::L).reverse.map (fun v => 2*v-1))
      ∀ (r : Nat) (I : r<S.length), r≤3 → 128*4^(j+13+r)-1≤S[r])
    (Wire : ∀ (p : Nat) (V : List Nat), V.length=j+366 →
      (∀ r : Nat, 2≤r → r≤346 →
        V[351-r]?.getD 0=
          ((((y::L).reverse.map (fun v => 2*v-1))[r]?.getD 0-60*4^(j+13+r)
            +76250534*4^r+2)-4*4^(j+13+r)-3)/2) →
      H452StripRawTailReads j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawExposedPays j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawExposedLower j (R.reverse.map (fun v => 2*v-1)) ((y::L).reverse.map (fun v => 2*v-1)) V →
      H452StripRawTailPays j g l (R.reverse.map (fun v => 2*v-1)) V →
      H452StripWireContext p V WirePay Carry)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452SecondBankGoal n j x WirePay Carry := by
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
  obtain ⟨Left,HS0⟩ := h452LaterD2LowSuffixFromRaw j h y (T+1) g l L R Past LR (by omega) Mark (h452UniformToDeposit _ _ _ PRaw) QRaw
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
  have WideQ : True → ∀ (k : Nat) (I : k<Qr.length), 4≤k → k≤347 →
      64*4^(j+13+k)+7≤Qr[k] := by
    intro Go
    have H := Broad
    have EQ0 : Qr=((Ly.reverse.map (fun v => 2*v-1))++Past) := by
      dsimp only [Qr,Past]
      rw [show 2*b1+1=262144*P-27 by omega,show 2*b0+1=9437184*P-319 by omega,
        show 2*q+1=29360128*P-34803 by omega,show 2*p+1=251658240*P-881251 by omega]
    simpa only [EQ0,Ly,T,Past] using H
  have P349 : Qr[349]?.getD 0=9216*4^(j+360)-319 := by
    have LY : (Ly.reverse.map (fun v => 2*v-1)).length=348 := by simp [Ly,LL]
    have K0 : 4^(j+360)=1024*P := by
      dsimp only [P]
      rw [LU,show j+360=(j+354+1)+5 by omega,Nat.pow_add,Nat.mul_comm,show (4:Nat)^5=1024 by decide]
    dsimp only [Qr]
    rw [List.getElem?_append_right (by omega),LY]
    simp only [show (349:Nat)-348=1 by decide,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    rw [show 2*b0+1=9437184*P-319 by omega,K0,←Nat.mul_assoc]
  have QW : ∀ (r : Nat) (I : r<Qr.length), r≤3 → 128*4^(j+13+r)-1≤Qr[r] := by
    intro r I Hr
    have LQ : r<(Ly.reverse.map (fun v => 2*v-1)).length := by simp [Ly,LL]; omega
    have H := QWide r LQ Hr
    have Eq : Qr=((Ly.reverse.map (fun v => 2*v-1))++[2*b1+1,2*b0+1,2*q+1,2*p+1]) := rfl
    simp only [Eq,List.getElem_append_left LQ]
    exact H
  have P347 : Qr[347]?.getD 0=512*4^(j+360)+2*x+1 := by
    have I : 347<(Ly.reverse.map (fun v => 2*v-1)).length := by simp [Ly,LL]
    dsimp only [Qr]
    rw [List.getElem?_append_left I,List.getElem?_eq_getElem I,Option.getD_some,List.getElem_map,List.getElem_reverse]
    have Ls : Ly.length=348 := by simp [Ly,LL]
    simp only [Ls,Ly,List.length_cons,LL,show (346:Nat)+1+1-1-347=0 by decide,List.getElem_cons_zero,T,Q,LU,
      show j+354+6=j+360 by omega]
    omega
  obtain ⟨t,cS,Pos,Len,Old,BC,Extra,Top,Head,MRail,PL,P4,Wide,Full,Odd,Anc,NewRead,Fresh,OlderRead,HeadRead,Out⟩ := bH452QuarterResetToF4CalibratedPeel
    j m a p q (g-1) (l-2) b0 b1 T (y-1) 67108864 x U' Pr Qr Mark LU' LPr DX PRaw Raw
    R0 R1 R2 R3 R4 End (by decide) (by decide) (by omega) (by omega) (by omega) J P347 P349 WideQ PWide QW At
  have Lead : ∀ (i : Nat) (I : i<cS.length), j-2≤i → i≤j+16 → 32*4^i+8589934595≤cS[i] := by
    intro i I M K
    have T := Full i M K
    simpa only [List.head?_drop,List.getElem?_eq_getElem I,Option.getD_some] using T
  have LenQ : Qr.length=352 := by simp [Qr,Ly,LL]
  have Pay (r : Nat) (I : 2≤r) (A : r≤346) : 64*4^(j+13+r)+7≤Qr[r]'(by omega) := by
    by_cases D : r≤3
    · have W := QW r (by omega) D
      have P : 1≤(4:Nat)^(j+13+r) := Nat.one_le_pow _ _ (by decide)
      omega
    · exact WideQ True.intro r (by omega) (by omega) (by omega)
  have S2 := bH452CalibratedTerminalThroughSecondBank j (l-2) x cS (by omega) (by omega) Len BC Top Old Extra Odd Head MRail PL P4 (Wide True.intro) Lead
    (by
      intro stripP V LV Read Tail Right TailPay Shallow
      have RawTail : H452StripRawTailReads j Pr V := by
        intro q low high
        have T := Tail q low high
        rw [NewRead q (by omega) high] at T
        have Pos : 1≤(4:Nat)^q := Nat.one_le_pow _ _ (by decide)
        omega
      have Paid : H452StripRawExposedPays j Pr V := by
        intro G i I
        rw [Right i I]
        have Pos : 1≤(4:Nat)^(j+i) := Nat.one_le_pow _ _ (by decide)
        by_cases H : i<13
        · have M := Fresh i H
          have K := G i H
          omega
        · let r := i-13
          have L0 : r<2 := by dsimp [r]; omega
          have E : j+13+r=j+i := by dsimp [r]; omega
          have K := QW r (by omega) (by omega)
          have M := OlderRead r L0
          rw [List.getElem?_eq_getElem (by omega : r<Qr.length),Option.getD_some,E] at M
          rw [E] at K
          omega
      have LeftPaid : H452StripRawTailPays j g l Pr V := by
        refine ⟨?_,?_⟩
        · exact ⟨by have A := Shallow.1; omega, by have B := Shallow.2; omega⟩
        intro L0 G
        refine TailPay J (by omega) ?_
        intro q low high
        have P := G q low high
        have Pos : 1≤(4:Nat)^q := Nat.one_le_pow _ _ (by decide)
        rw [NewRead q (by omega) high]
        omega
      have Lower : H452StripRawExposedLower j Pr ((y::L).reverse.map (fun v => 2*v-1)) V := by
        intro i I
        rw [Right i I]
        have Pos : 1≤(4:Nat)^(j+i) := Nat.one_le_pow _ _ (by decide)
        by_cases H : i<13
        · rw [ite_eq_left H]
          have M := Fresh i H
          have S := Nat.sub_le_sub_right M (32*4^(j+i)+1)
          rw [Nat.sub_sub,show (16*4^(j+i)-2)+(32*4^(j+i)+1)=48*4^(j+i)-1 by omega] at S
          exact S
        · rw [ite_eq_right H]
          let r := i-13
          have L0 : r<2 := by dsimp [r]; omega
          have E : j+13+r=j+i := by dsimp [r]; omega
          have M := OlderRead r L0
          have IQ : r<((y::L).reverse.map (fun v => 2*v-1)).length := by simp [LL]; omega
          have EQ : Qr=((y::L).reverse.map (fun v => 2*v-1))++[2*(T+1)-1,2*b1+1,2*b0+1,2*q+1,2*p+1] := by
            simp only [Qr,Ly,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
          have QR : Qr[r]?.getD 0=((y::L).reverse.map (fun v => 2*v-1))[r]?.getD 0 := by
            rw [EQ,List.getElem?_append_left IQ]
          rw [QR,E] at M
          have S := Nat.sub_le_sub_right M (32*4^(j+i)+1)
          rw [Nat.sub_sub,show 32*4^(j+i)+(32*4^(j+i)+1)=64*4^(j+i)+1 by omega] at S
          exact S
      refine Wire stripP V LV ?_ RawTail Paid Lower LeftPaid
      intro r r0 r1
      have E := h452GapRawFirstRead j r Qr cS [48*4^(j+365)+2783241,64*4^(j+365)+1]
        LenQ (by simp) Anc r0 (by omega) (Pay r r0 r1)
      have R := Read r r0 r1 E.1
      rw [E.2] at R
      have QR : Qr[r]'(by omega)=((y::L).reverse.map (fun v => 2*v-1))[r]?.getD 0 := by
        have K : r<((y::L).reverse.map (fun v => 2*v-1)).length := by simp [LL]; omega
        have EQ : Qr=((y::L).reverse.map (fun v => 2*v-1))++[2*(T+1)-1,2*b1+1,2*b0+1,2*q+1,2*p+1] := by
          simp only [Qr,Ly,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
        rw [List.getElem_of_eq EQ,List.getElem_append_left K,List.getElem?_eq_getElem K,Option.getD_some]
      rwa [QR] at R) Out
  obtain ⟨t',ae,be,pe,ke,ve,fe,he,we,TT,NN,K,VA,VB,VP,VE,VEX,Shape,Res⟩ := S2
  exact ⟨t',ae,be,pe,ke,ve,fe,he,we,TT,by omega,K,VA,VB,VP,VE,VEX,Shape,Res⟩

theorem bH452LaterD2ThroughSecondBankFromQuartersRich {n : Nat} {WirePay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 33554456≤g) (F : 10≤l)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 8*4^(j+360)+4≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i → 128*4^i≤R.reverse[i])
    (Bottom : ∀ (i : Nat) (I : i<R.reverse.length), i<11 → 96*4^i+33554433≤R.reverse[i])
    (Older : ∀ (i : Nat) (I : i<L.reverse.length), 64*4^(j+13+i)≤L.reverse[i])
    (Wire : ∀ (p : Nat) (V : List Nat), V.length=j+366 →
      (∀ r : Nat, 2≤r → r≤346 →
        V[351-r]?.getD 0=
          ((((y::L).reverse.map (fun v => 2*v-1))[r]?.getD 0-60*4^(j+13+r)
            +76250534*4^r+2)-4*4^(j+13+r)-3)/2) →
      H452StripRawTailReads j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawExposedPays j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawExposedLower j (R.reverse.map (fun v => 2*v-1)) ((y::L).reverse.map (fun v => 2*v-1)) V →
      H452StripRawTailPays j g l (R.reverse.map (fun v => 2*v-1)) V →
      H452StripWireContext p V WirePay Carry)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452SecondBankGoal n j x WirePay Carry := by
  have P := h452RawThinPrefixFromHalfCounts R (h452QuarterNewRawEntry R Deep Bottom)
  have LP := h452QuarterOlderRawEntry j L Older
  have Q := h452RawQCalibratedSuffix j x y L LL
    (h452RawOlderBeforeMarkFromHalfCounts j L (by intro i I; have M := LP i I; omega)) (by omega)
  have BW := h452D2RawOlderStartupBounds j x y L
    [262144*4^(j+355)-27,9437184*4^(j+355)-319,29360128*4^(j+355)-34803,251658240*4^(j+355)-881251]
    LL YP (by intro i I _; exact LP i I)
  have E : U.length+6=j+360 := by omega
  have PF : U.length+1=j+355 := by omega
  have PW : let P := R.reverse.map (fun v => 2*v-1)
      ∀ (i : Nat) (I : i<P.length), 11≤i → 256*4^i-1≤P[i] := by
    intro P i I H
    have K : i<R.reverse.length := by simpa only [P,List.length_map] using I
    have K0 := Deep i K H
    simp only [P,List.getElem_map]
    omega
  have QW : let T := 256*4^(U.length+6)+x+1
      let S := ((T::y::L).reverse.map (fun v => 2*v-1))
      ∀ (r : Nat) (I : r<S.length), r≤3 → 128*4^(j+13+r)-1≤S[r] := by
    intro T S r I B
    have K : r<L.reverse.length := by simp [LL]; omega
    have M := Older r K
    have H0 : r<(L.reverse.map (fun v => 2*v-1)).length := by simpa only [List.length_map] using K
    simp only [S,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append,List.getElem_append_left H0,List.getElem_map]
    omega
  exact bH452LaterD2ThroughSecondBankQuarterRawRich j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y G F Mark P (by simpa only [E,PF] using Q) (by simpa only [E,PF] using BW) PW QW Wire H

theorem bH452LaterD2ThroughSecondBankFromPhysicalQuartersRich {n : Nat} {WirePay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 67109090≤44*4^1+2*g+2) (F : 66≤44*4^0+2*l+2)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 8*4^(j+360)+4≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i →
      h452QuarterCredit 15 (i+4) (44*4^(i+2)+2*R.reverse[i]+2))
    (Bottom : ∀ (i : Nat) (I : i<R.reverse.length), i<11 →
      7*4^(i+4)/2+67108868≤44*4^(i+2)+2*R.reverse[i]+2)
    (Older : ∀ (i : Nat) (I : i<L.reverse.length),
      h452QuarterCredit 13 (j+17+i) (44*4^(j+15+i)+2*L.reverse[i]+2))
    (Wire : ∀ (p : Nat) (V : List Nat), V.length=j+366 →
      (∀ r : Nat, 2≤r → r≤346 →
        V[351-r]?.getD 0=
          ((((y::L).reverse.map (fun v => 2*v-1))[r]?.getD 0-60*4^(j+13+r)
            +76250534*4^r+2)-4*4^(j+13+r)-3)/2) →
      H452StripRawTailReads j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawExposedPays j (R.reverse.map (fun v => 2*v-1)) V →
      H452StripRawExposedLower j (R.reverse.map (fun v => 2*v-1)) ((y::L).reverse.map (fun v => 2*v-1)) V →
      H452StripRawTailPays j g l (R.reverse.map (fun v => 2*v-1)) V →
      H452StripWireContext p V WirePay Carry)
    (H : let Q := 4^(U.length+6); let N := 1024*Q
      MacroAt n
        ⟨.mEL,(.O,2)::(.W,1216*Q+2*x-2)::(.Z,1)::
          passWidthStack (geoWidths 44 (y::z::s1::s2::s3::s4::s5::s6::U)) passBase,
          [(.W,1),(.O,1),(.W,N-1),(.O,1),(.W,9)]⟩) :
    H452SecondBankGoal n j x WirePay Carry := by
  have H0 := h452RawAnchorPhysical g l
  apply bH452LaterD2ThroughSecondBankFromQuartersRich j x y z s1 s2 s3 s4 s5 s6 h g l U L R
    J LU LL LR Split Y (H0.1.mpr G) (H0.2.mpr F) Mark YP _ _ _ Wire H
  · intro i I M
    exact (h452NewPhysicalRawQuarter i _).1 (Deep i I M)
  · intro i I M
    exact (h452NewPhysicalRawBottom i _).1 (Bottom i I M)
  · intro i I
    have H := h452OldPhysicalRawQuarter (j+13+i) (L.reverse[i])
    apply H.mp
    have D : j+13+i+4=j+17+i := by omega
    have K : j+13+i+2=j+15+i := by omega
    simpa only [D,K] using Older i I

#print axioms bH452LaterD2ThroughSecondBankFromPhysicalQuartersRich
end BB6.H452
