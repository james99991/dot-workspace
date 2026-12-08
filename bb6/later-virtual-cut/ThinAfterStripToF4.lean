import ThinReadyToF4
import ThinLeadArithmetic
import ThinStartupTailHealth
import ThinStartupIndexHealth
import ThinBroadHealth
import MixedD2ThroughThinLink
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- All branch and time claims are for the deterministic macro trace.
The returned protected word is the same one needed by startup. -/
theorem bH452AfterStripThroughF4WithLeadingBounds {n t j p : Nat} 
    (U : List Nat) (N : n≤t) (LU : U.length=j+366) (J : 1≤j)
    (Mark : U[3]?.getD 0=152501068*4^347-14)
    (Scale : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6)
    (Pay : let W := (U.take 366).map (fun v => v-1)
      ∀ (i : Nat) (I : i<W.length), 2*4^(W.length-1-i)≤
        (h452StripControl0::h452StripControl1::W)[i]'(by simp only [List.length_cons]; omega)+2)
    (Fixed0 : 9760068352*4^345+3≤U[2]?.getD 0)
    (Fixed1 : 9760068352*4^346+3≤U[1]?.getD 0)
    (Fixed2 : 9760068352*4^347+3≤U[0]?.getD 0)
    (Controls : (∀ (i : Nat) (I : i<U.length), 360≤i → i≤363 → 501≤U[i]) ∧
      (∀ (i : Nat) (I : i<U.length), 364≤i → i≤366 → 3≤U[i]))
    (Older : ∀ (r : Nat) (I : r<U.length) (B : 4≤r) (A : r≤347),
      38125267*4^r+3≤U[351-r]'(by omega))
    (Leading : ∀ (i : Nat) (I : i<U.length), 348≤i → i≤366 → 4294967296≤U[i])
    (At : let W := (U.take 366).map (fun v => v-1)
      let (a',b',R,dt) := h452NormalizeStripResult h452StripControl0 h452StripControl1 W [2*p+1,9]
      MacroAt (t+4+dt) ⟨.mBR,h452NormalizeStripLeft a' b' []
        ((.Z,1)::h452PostBandTurnStack (U.drop 366) [(.W,1),(.O,1)]),oddRelayFeed R⟩) :
    H452F4Goal n := by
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
    obtain ⟨endTime,x,y,p',r',U',S',Ptime,Psize,Pnz,End⟩ :=
      bH452ThinReadyToF4 r q (X.1-2) (X.2.1-2) (c-2) T S A B SR LA LB ControlAll RO Both Healthy Hi
    exact ⟨endTime,x,y,p',r',U',S',by omega,Psize,Pnz,End⟩
#print axioms bH452AfterStripThroughF4WithLeadingBounds
end BB6.H452
