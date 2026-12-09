import H452NextGapBankTied
import H452NextGapExactMachine
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

/-- At the end of the literal gap the exact exposed widths and the
left tail originate at the same actual indexed strip witness. -/
def h452GapKExact (j x : Nat) : Nat :=
  let Q := 4^(j+360)
  let N := 1024*Q
  let D := 448*Q+2*x-14522+1
  let z := (61*N-383604-h452FirstALongJ)/3
  D-5-2*(N-8700)-2*z

def h452GapKnownWidth (j x y : Nat) (Q : List Nat) (i : Nat) : Nat :=
  if i<344 then Q[i+2]?.getD 0-64*4^(j+15+i)+2
  else if i=344 then 2*y-16*4^(j+360)+1
  else if i=345 then h452GapKExact j x-5
  else h452GapMExact j-41

def H452GapBankExactRead (j x y : Nat) (Q X : List Nat) : Prop :=
  (∀ i : Nat, i<347 → X[i]?.getD 0=h452GapKnownWidth j x y Q i) ∧
  16*(224*(1024*4^(j+360))-1577056)+64*h452FirstALongJ+831≤X[347]?.getD 0

private theorem bankSkip (P S : List Nat) (n i : Nat) (H : P.length=n) :
    (P++S)[n+i]?.getD 0=S[i]?.getD 0 := by
  rw [List.getElem?_append_right (by omega : P.length≤n+i),H,Nat.add_sub_cancel_left]

private theorem bankSelect (j : Nat) (Q P : List Nat) (a b c d : Nat)
    (PL : P.length=344) (B : H452GapWireSourceRead j (fun i => Q[i+2]?.getD 0) P) :
    ∀ i : Nat, i<347 → (P++[a,b,c,d])[i]?.getD 0=
      if i<344 then Q[i+2]?.getD 0-64*4^(j+15+i)+2
      else if i=344 then a else if i=345 then b else c := by
  intro i I
  by_cases H : i<344
  · have R : i<P.length := by omega
    rw [List.getElem?_append_left R,ite_eq_left H]
    exact B.2 i H
  · have S : i=344 ∨ i=345 ∨ i=346 := by omega
    rcases S with rfl|rfl|rfl
    · change (P++[a,b,c,d])[344+0]?.getD 0=a
      rw [bankSkip _ _ _ _ PL]
      rfl
    · change (P++[a,b,c,d])[344+1]?.getD 0=b
      rw [bankSkip _ _ _ _ PL]
      rfl
    · change (P++[a,b,c,d])[344+2]?.getD 0=c
      rw [bankSkip _ _ _ _ PL]
      rfl

private theorem bankLastLower (P : List Nat) (a b c F u v w : Nat)
    (PL : P.length=344) :
    u+v+w≤(P++[a,b,c,F+u+v+w])[347]?.getD 0 := by
  change _≤(P++[a,b,c,F+u+v+w])[344+3]?.getD 0
  rw [bankSkip _ _ _ _ PL]
  change u+v+w≤F+u+v+w
  omega

private theorem exactBankPack (j x y a F : Nat) (Q P X : List Nat)
    (PL : P.length=344) (E : X=P++[a,h452GapKExact j x-5,h452GapMExact j-41,
      F+16*(224*(1024*4^(j+360))-1577056)+64*h452FirstALongJ+831])
    (W : H452GapFullWireExact j y Q (P++[a])) :
    H452GapBankExactRead j x y Q X := by
  have B : H452GapWireSourceRead j (fun i => Q[i+2]?.getD 0) P := by
    simpa only [List.dropLast_append_cons,List.dropLast_singleton,List.append_nil] using W.2.1
  have C : a=2*y-16*4^(j+360)+1 := by
    simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.getD_some] using W.2.2
  constructor
  · intro i I
    have H := bankSelect j Q P a (h452GapKExact j x-5) (h452GapMExact j-41)
      (F+16*(224*(1024*4^(j+360))-1577056)+64*h452FirstALongJ+831) PL B i I
    rwa [E,h452GapKnownWidth,←C]
  · rw [E]
    exact bankLastLower _ _ _ _ _ _ _ _ PL

def H452AfterLongGapExactBankTied (n j x y g l : Nat) (Q P : List Nat) : Prop :=
  ∃ (m v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 : Nat)
    (X U : List Nat) (T : List (TokL × Nat)), n < m ∧ X.length=348 ∧ H452GapBankExactRead j x y Q X ∧
    U.length=j+366 ∧ H452GapStripIndexed j Q U ∧ H452StripRawTailReads j P U ∧ H452StripRawExposedPays j P U ∧ H452StripRawTailPays j g l P U ∧
    T=(.Z,1)::h452PostBandTurnStack (U.drop 368) [(.W,1),(.O,1)] ∧
    v14=U[365]?.getD 0 ∧ v15=U[366]?.getD 0+1 ∧ v16=U[367]?.getD 0+1 ∧
    (let V := [2*v13+1,2*v12+1,2*v11+1,2*v10+1,2*v9+1,2*v8+1,2*v7+1,2*v6+1,
      2*v5+1,2*v4+1,2*v3+1,2*v2+1,2*v1+1,2*v0+1,2*v17+1]
     ∀ i : Nat, i<15 → V[i]?.getD 0+1=2*U[364-i]?.getD 0+4-4*4^i) ∧
    ClockBudget ((192*4^(j-1)-4)*4^15) (clockSweep 3074958752 X) ∧
    (∀ (i : Nat) (I : i+1<X.length),
      (192*4^(j-1)-4)*4^(15+i)+2≤
        (clockSweep 3074958752 X)[i]'(by rw [clockSweep_length]; omega)+1) ∧
    (∀ (I : 347 < (clockSweep 3074958752 X).length),
      4^363+16*4^(363+(j-1))+2≤(clockSweep 3074958752 X)[347]'I+1) ∧
    MacroAt m
      ⟨.mBR,(.O,2)::(.W,2*v14+2)::(.Z,0)::(.W,2*v15+1)::(.O,0)::(.W,2*v16)::T,
       (.O,0)::(.Z,0)::(.O,0)::(.W,2*v13+1)::corePack
         ([2*v12+1,2*v11+1,2*v10+1,2*v9+1,2*v8+1,2*v7+1,2*v6+1,2*v5+1,2*v4+1,2*v3+1,
           2*v2+1,2*v1+1,2*v0+1,2*v17+1]++clockSweep 3074958752 X)⟩

theorem bH452GuardedD2ThroughLongGapExactBankTied {n : Nat}
    (j x y z s1 s2 s3 s4 s5 s6 h g l : Nat) (U L R : List Nat)
    (J : 17≤j) (LU : U.length=j+354) (LL : L.length=346) (LR : R.length=j+12)
    (Split : z::s1::s2::s3::s4::s5::s6::U=(L++h::R)++[g,l])
    (Y : 1≤y) (G : 67109090≤44*4^1+2*g+2) (Floor : 66≤44*4^0+2*l+2)
    (Mark : 3*(44*4^(j+14)+2*h+2)+76250530=136*4^(j+14))
    (YP : 16*4^(j+360)≤y)
    (Deep : ∀ (i : Nat) (I : i<R.reverse.length), 11≤i →
      h452QuarterCredit 15 (i+4) (44*4^(i+2)+2*R.reverse[i]+2))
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
    H452AfterLongGapExactBankTied n j x y g l ((y::L).reverse.map (fun v => 2*v-1)) (R.reverse.map (fun v => 2*v-1)) := by
  let P := R.reverse.map (fun v => 2*v-1)
  let Q := (y::L).reverse.map (fun v => 2*v-1)
  have En := bH452LaterD2ToExactGapCarrying
      (Carry:= fun L head => ∃ V : List Nat, V.length=j+366 ∧
        H452GapStripIndexed j Q V ∧ H452StripRawTailReads j P V ∧ H452StripRawExposedPays j P V ∧ H452StripRawTailPays j g l P V ∧ H452GapStripPayload V L head) j x y z s1 s2 s3 s4 s5 s6 h g l U L R
      J LU LL LR Split Y G Floor Mark YP Deep Bottom Older Head (by
        intro p V LV Slots Tail Right Left
        unfold H452StripWireContext
        intro q r s u R A B
        dsimp only
        intro Exact LR LA LB SplitW Health Lead Wide
        refine ⟨trivial,?_⟩
        have PC := h452LateStripProducesPayload p q r s u V R (by omega) LR Wide Exact Lead
        change h452RefinedGapCarry _ _ _ _ _ _ _ _ at PC
        unfold h452RefinedGapCarry h452StartupGapCarry at PC ⊢
        exact ⟨V,LV,Slots,Tail,Right,Left,PC⟩) H
  dsimp only at En
  obtain ⟨t,k,i,F,v17,W,X,L0,Time,WL,XL,Wire,Credits,Kbal,Eq,S,Payload,At⟩ := En
  obtain ⟨KO,MO,FO,MB⟩ := Credits
  have Banks := h452CombinedFinalPayers j _ _ (1216*4^(j+360)+2*x-1) h452FirstALongJ J Head Kbal MB
  have B : ClockBudget 3074958752 X := by
    rw [Eq]
    exact h452GapBudgetOfActualBank j k _ _ F _ _ _ Wire.1 KO MO FO Banks
  have XN : X≠[] := by intro I; simp [I] at XL
  have Combined (i : Nat) (I : i+1<X.length) : h452CombinedGapBill j i≤X[i]'(by omega) := by
    subst X
    exact h452GapCombinedAtActualBank j k _ _ _ _ Wire.1 Banks i I
  have Term : 4^363+16*4^(363+(j-1))+1≤X[347]'(by omega)+3074958752*4^347 := by
    subst X
    have PL : ((i::W).reverse.map (fun v => 2*v+3)).length=344 := by simp [WL]
    apply Nat.le_trans (h452GapActualTerminalCredit j F h452FirstALongJ J)
    apply Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_right _ _)
    simp only [List.getElem_append_right (by omega : ((i::W).reverse.map (fun v => 2*v+3)).length≤347),
      PL, show (347:Nat)-344=3 by decide,List.getElem_cons_succ,List.getElem_cons_zero]
  obtain ⟨U0,Ulen,Data,RawTail,Right,Left,CP⟩ := Payload
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17',T,LE,HE,Tail,A0,A1,A2,Reads⟩ := CP
  have E17 : v17=v17' := by omega
  subst v17'
  rw [LE] at At
  have Out := bH452NormalizeElevenEndThroughTallShort v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
    v12 v13 v14 v15 v16 v17 T X XN B (by simpa only [h452GapLeftStencil] using At)
  have Inherited (i : Nat) (I : i+1<X.length) :=
    h452GapSweepCombinedPayer j i X I (Combined i I)
  have Budget := h452LateInheritedClockBudget j X XL B Inherited
  have XM : H452GapBankExactRead j x y Q X := by
    have PL : ((i::W).reverse.map (fun v => 2*v+3)).length=344 := by simp [WL]
    exact exactBankPack j x y _ _ Q _ X PL Eq Wire
  exact ⟨_,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,X,U0,T,by omega,XL,XM,Ulen,Data,RawTail,Right,Left,Tail,A0,A1,A2,Reads,Budget,Inherited,
    fun _ => h452GapSweepTerminal (j-1) X XL Term,Out⟩

#print axioms bH452GuardedD2ThroughLongGapExactBankTied
end BB6.H452


