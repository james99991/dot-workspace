import H452F4SecondBank
import ThinReadyToF4
import ThinLeadArithmetic
import ThinStartupTailHealth
import ThinStartupIndexHealth
import ThinBroadHealth
import MixedD2ThroughThinLink
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536
/-- The extra property is about the actual startup wire, before the
Tall, bank and Eleven moves erase the original coordinate labels. -/
def H452StripWireContext (p : Nat) (U : List Nat) (WirePay : List Nat → Prop) (Carry : (List (TokL × Nat)) → Nat → Prop := fun _ _ => True) : Prop :=
  ∀ (q r s u : Nat) (R A B : List Nat),
      let W := (U.take 366).map (fun v => v-1)
      let S := (2*s+7)::(2*u+7)::clockSweep 512 R
      (h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]).2.2.1=
        (2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R →
      R.length=364 → A.length=344 → B.length=7 →
      S.drop 14=A++(2340267520*4^A.length-25)::B →
      h452NormalizeTallHealth 2340267520 (A++(2340267520*4^A.length+9)::B) →
      (∀ i : Nat, i<14 → (S[i]?.getD 0)%2=1 ∧ 4294967295≤S[i]?.getD 0) →
      (∀ i : Nat, 348≤i → i≤366 → 4294967296≤U[i]?.getD 0) →
      WirePay (h452StartupFullPacket ((S[11]?.getD 0-4294967295)/2)
        ((S[12]?.getD 0-4294967295)/2) ((S[13]?.getD 0-4294967295)/2) A B) ∧
      h452RefinedGapCarry Carry r q
        ((h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]).1-2)
        ((h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]).2.1-2)
        ((U[366]?.getD 0)-2) S
        ((.Z,1)::h452PostBandTurnStack (U.drop 367) [(.W,1),(.O,1)])

theorem bH452AfterStripThroughSecondBank {n t j p x0 : Nat} {WirePay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop} 
    (U : List Nat) (N : n≤t) (LU : U.length=j+366) (J : 1≤j)
    (Mark : U[3]?.getD 0=152501068*4^347-14)
    (Scale : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6)
    (Pay : let W := (U.take 366).map (fun v => v-1)
      ∀ (i : Nat) (I : i<W.length), 2*4^(W.length-1-i)≤
        (h452StripControl0::h452StripControl1::W)[i]'(by simp only [List.length_cons]; omega)+2)
    (FixedExact0 : U[2]?.getD 0=4096*4^(j+360)+38125267*4^349-160)
    (FixedExact1 : U[1]?.getD 0=12288*4^(j+360)+8*(76250534*4^348)-17402)
    (FixedExact2 : U[0]?.getD 0=114688*4^(j+360)+32*(76250534*4^348)-440626)
    (FixedLeft : U[4]?.getD 0=9760068352*4^343+224*4^(j+360)+x0)
    (Controls : (∀ (i : Nat) (I : i<U.length), 360≤i → i≤363 → 501≤U[i]) ∧
      (∀ (i : Nat) (I : i<U.length), 364≤i → i≤366 → 3≤U[i]))
    (Older : ∀ (r : Nat) (I : r<U.length) (B : 4≤r) (A : r≤347),
      38125267*4^r+3≤U[351-r]'(by omega))
    (Leading : ∀ (i : Nat) (I : i<U.length), 348≤i → i≤366 → 4294967296≤U[i])
    (Wire : H452StripWireContext p U WirePay Carry)
    (At : let W := (U.take 366).map (fun v => v-1)
      let (a',b',R,dt) := h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]
      MacroAt (t+4+dt) ⟨.mBR,h452NormalizeStripLeft a' b' []
        ((.Z,1)::h452PostBandTurnStack (U.drop 366) [(.W,1),(.O,1)]),oddRelayFeed R⟩) :
    H452SecondBankGoal n j x0 WirePay Carry := by
  have P := h452FixedThreeStartupDeposits j
  have Fixed0 : 9760068352*4^345+3≤U[2]?.getD 0 := by rw [FixedExact0]; have C := P.1; omega
  have Fixed1 : 9760068352*4^346+3≤U[1]?.getD 0 := by rw [FixedExact1]; have C := P.2.1; omega
  have Fixed2 : 9760068352*4^347+3≤U[0]?.getD 0 := by rw [FixedExact2]; have C := P.2.2; omega
  let W := (U.take 366).map (fun v => v-1)
  let X := h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]
  have LW : W.length=366 := by simp [W]; omega
  change ∀ (i : Nat) (I : i<W.length), 2*4^(W.length-1-i)≤
    (h452StripControl0::h452StripControl1::W)[i]'(by simp only [List.length_cons]; omega)+2 at Pay
  have B := h452PreDonorPays366PlusTwo j p Scale
  rw [←LW] at B
  have B2 : ClockBudget 2 X.2.2.1 :=
    h452StripOutputReserveOfPowers 2 h452StripControl0 h452StripControl1 p W
      (by intro i I; have Y := Pay i I; omega) B
  have C0 (i : Nat) (I : i<W.length) (Lo : 360≤i) (Hi : i≤363) : 500≤W[i] := by
    have H := Controls.1 i (by omega) Lo Hi
    simp only [W,List.getElem_map,List.getElem_take]
    omega
  have C1 (i : Nat) (I : i<W.length) (Lo : 364≤i) (Hi : i≤365) : 2≤W[i] := by
    have H := Controls.2 i (by omega) Lo (by omega)
    simp only [W,List.getElem_map,List.getElem_take]
    omega
  obtain ⟨q,r,s,u,R,Right,LenR⟩ :=
    h452StripRightFirstFour h452StripControl0 h452StripControl1 p W LW C0 B2
  obtain ⟨AL,BL⟩ := h452StripTerminalGuard h452StripControl0 h452StripControl1 p W LW
    (C1 364 (by omega) (by decide) (by decide)) (C1 365 (by omega) (by decide) (by decide))
  change 2≤X.1 at AL
  change 2≤X.2.1 at BL
  cases E : U.drop 366 with
  | nil =>
    have H := congrArg List.length E
    simp only [List.length_drop,LU,List.length_nil] at H
    omega
  | cons c V =>
    have I : 366<U.length := by omega
    have C : c=U[366]'I := by
      have H := congrArg (fun V : List Nat => V.head?) E
      simpa only [List.head?_drop,List.getElem?_eq_getElem I,List.head?_cons,Option.some.injEq] using H.symm
    have C2 : 3≤c := by rw [C]; exact Controls.2 366 I (by decide) (by decide)
    have E0 : 2*(X.1-2)+7=2*X.1+3 := by omega
    have E1 : 2*(X.2.1-2)+8=2*X.2.1+4 := by omega
    have E2 : 2*(c-2)+7=2*c+3 := by omega
    let T := (.Z,1)::h452PostBandTurnStack V [(.W,1),(.O,1)]
    have State : MacroAt (t+4+X.2.2.2) ⟨.mBR,h452NormalizeStripLeft X.1 X.2.1 []
        ((.Z,1)::h452PostBandTurnStack (U.drop 366) [(.W,1),(.O,1)]),oddRelayFeed X.2.2.1⟩ := by
      change (let (a',b',R,dt) := X; MacroAt (t+4+dt)
        ⟨.mBR,h452NormalizeStripLeft a' b' [] ((.Z,1)::h452PostBandTurnStack (U.drop 366) [(.W,1),(.O,1)]),
          oddRelayFeed R⟩) at At
      cases EX : X with
      | mk aa P =>
        rcases P with ⟨bb,R0,dt⟩
        simp only [EX] at At
        exact At
    change X.2.2.1=_ at Right
    rw [Right] at B2 State
    have Hi := bH452NormalizeShortThroughThin27 (X.1-2) (X.2.1-2) q r s u (c-2) T R
      (by intro Z; simp [Z] at LenR) B2 (by
        simpa only [E0,E1,E2,E,T,h452NormalizeStripLeft,List.foldr_nil,h452PostBandTurnStack,
          List.foldr_cons] using State)
    have Eq : (h452StripControl1::W)[4]'(by simp only [List.length_cons]; omega)=152501068*4^347-15 := by
      simp only [List.getElem_cons_succ,W,List.getElem_map,List.getElem_take]
      rw [List.getElem?_eq_getElem (by omega : 3<U.length),Option.getD_some] at Mark
      rw [Mark]
    obtain ⟨M,EM⟩ := h452StartupMarkedRailOfStrip h452StripControl0 h452StripControl1 p
      (2*q+9) (2*r+15) (2*s+39) (2*u+135) s u W R LW Eq Right (by omega)
    let S := (2*s+7)::(2*u+7)::clockSweep 512 R
    have SL : (S.drop 14).length=352 := by
      simp only [S,List.length_drop,List.length_cons,clockSweep_length,LenR]
    have EI : (S.drop 14)[344]?.getD 0=2340267520*4^344-25 := by
      rw [List.getElem?_eq_getElem M,Option.getD_some,EM]
    have B0 : ClockBudget 512 R := by
      cases R with
      | nil => simp at LenR
      | cons h R => exact B2.2.2.2.2.2.2.2.2
    have B1 := clockBudgetSweep 512 0 R (by decide) (by simpa only [Nat.add_zero] using B0)
    have Odd : ∀ w∈S.drop 14, w%2=1 := by
      intro w M
      have K := List.mem_of_mem_drop M
      simp only [S,List.mem_cons] at K
      rcases K with rfl | rfl | Mem
      · omega
      · omega
      · exact h452BudgetAllOdd 0 _ B1 w Mem
    have Front := h452MixedProtectedPrefixFullyPaid h452StripControl0 h452StripControl1 p
      (2*q+9) (2*r+15) (2*s+39) (2*u+135) s u U R (by omega) LenR Right Older
    have Tail := h452PostThinProtectedTail j p (2*q+9) (2*r+15) (2*s+39) (2*u+135) s u U R
      (by omega) LenR Scale Right Fixed0 Fixed1 Fixed2
    obtain ⟨A,B,LA,LB,Both,Healthy⟩ :=
      h452NormalizeStartupVirtualFromRight (S.drop 14) SL EI Odd Front Tail
    have HLead := h452ThinLeadRightPayment h452StripControl0 h452StripControl1 p q r s u U R
      (by omega) LenR Right (by intro i I M K; exact Leading i I M (by omega))
    have L364 := Leading 364 (by omega) (by decide) (by decide)
    have L365 := Leading 365 (by omega) (by decide) (by decide)
    have L366 := Leading 366 (by omega) (by decide) (by decide)
    have C3 : 4294967296≤c := by rw [C]; exact L366
    have WR0 : 4294967295≤W[364]'(by omega) := by
      simp only [W,List.getElem_map,List.getElem_take]; omega
    have WR1 : 4294967295≤W[365]'(by omega) := by
      simp only [W,List.getElem_map,List.getElem_take]; omega
    obtain ⟨X0,X1⟩ := h452StripTerminalGuardAt h452StripControl0 h452StripControl1 p 4294967295 W LW WR0 WR1
    change 4294967295≤X.1 at X0
    change 4294967295≤X.2.1 at X1
    have RO (i : Nat) (I : i<S.length) (B : i<14) : S[i]%2=1 ∧ 4294967295≤S[i] := by
      have P := HLead.2.2 i I B
      have OddAll : ∀ w∈S, w%2=1 := by
        intro w M
        simp only [S,List.mem_cons] at M
        rcases M with rfl | rfl | M
        · omega
        · omega
        · exact h452BudgetAllOdd 0 _ B1 w M
      exact ⟨OddAll _ (List.getElem_mem I),P⟩
    have SR : S.length=366 := by simp [S,LenR]
    have ControlAll : 2147483645≤r ∧ 2147483645≤q ∧ 2147483645≤X.1-2 ∧
        2147483645≤X.2.1-2 ∧ 2147483645≤c-2 := by
      exact ⟨HLead.2.1,HLead.1,by omega,by omega,by omega⟩
    have STail : ∃ g T0, T=(.Z,1)::(.W,2*g+1)::T0 := by
      cases V with
      | nil => exact ⟨0,[(.O,1)],rfl⟩
      | cons g V =>
        refine ⟨g+1,(.Z,1)::h452PostBandTurnStack V [(.W,1),(.O,1)],?_⟩
        simpa only [T,h452PostBandTurnStack,List.foldr_cons,
          show ∀ a : Nat, 2*(a+1)+1=2*a+3 by intro r; omega]
    have WC := Wire q r s u R A B Right LenR LA LB Both Healthy (by
        intro i I
        rw [List.getElem?_eq_getElem (by omega : i<S.length),Option.getD_some]
        exact RO i (by omega) I) (by
        intro i I J
        rw [List.getElem?_eq_getElem (by omega : i<U.length),Option.getD_some]
        exact Leading i (by omega) I J)
    have U367 : U.drop 367=V := by
      rw [show (367:Nat)=366+1 by decide,←List.drop_drop,E]
      rfl
    have CH : U[366]?.getD 0=c := by rw [List.getElem?_eq_getElem I,Option.getD_some,←C]
    have Payload : h452RefinedGapCarry Carry r q (X.1-2) (X.2.1-2) (c-2) S T := by
      simpa only [U367,CH,X,W,S,T] using WC.2
    have Done := bH452ThinReadyToF4Refined r q (X.1-2) (X.2.1-2) (c-2) T S A B STail SR LA LB ControlAll RO Both Healthy
      WC.1 Payload Hi
    have Shift : B=(S.drop 14).drop 345 := by
      rw [Both,show (345:Nat)=A.length+1 by omega,←List.drop_drop,List.drop_left,List.drop_succ_cons,List.drop_zero]
    have BO : ∀ w∈B, w%2=1 := by intro w M; exact Odd w (List.mem_of_mem_drop (Shift ▸ M))
    have L := h452F4ProtectedLast j x0 p (2*q+9) (2*r+15) (2*s+39) (2*u+135) s u U R A B
      (by omega) LenR LA Right (by simpa only [LA] using Both) FixedLeft
    obtain ⟨D0,D1,D2,D3⟩ := h452F4ExactFirstThreeRight j p
      (2*q+9) (2*r+15) (2*s+39) (2*u+135) s u U R B (by omega) LenR LB Right Shift
      FixedExact0 FixedExact1 FixedExact2
    obtain ⟨D4,D5,D5b,D5x⟩ := h452F4FifthAndSixth j p
      (2*q+9) (2*r+15) (2*s+39) (2*u+135) s u W R B LW LenR LB Scale Right Shift
    have D6 := h452F4LastParity B LB BO
    have End := bH452SecondBankFromFirst _ _ _ (bH452FirstBankFromExact _ j x0 A B Done L
      ⟨D0,D1,D2,D3,D4,D5,D5b,D6,D5x⟩)
    obtain ⟨te,ae,be,pe,ke,ve,fe,he,we,TT,NN,K,VA,VB,VP,VE,VEX,Shape,Res⟩ := End
    exact ⟨te,ae,be,pe,ke,ve,fe,he,we,TT,by omega,K,VA,VB,VP,VE,VEX,Shape,Res⟩
#print axioms bH452AfterStripThroughSecondBank
end BB6.H452
