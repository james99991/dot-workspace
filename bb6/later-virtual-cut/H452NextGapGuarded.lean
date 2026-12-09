import H452NextGapWireMachine
import H452NextGapSweepReserve
import H452NextLatePacking
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3500000
set_option maxRecDepth 65536

theorem h452GapBudgetOfActualBank (j h K M F C J : Nat) (P : List Nat)
    (Wire : H452GapFullWirePaid j (P++[2*h+5]))
    (KO : K%2=0) (MO : M%2=0) (FO : F%2=0)
    (Bank : h452CombinedGapBill j 345≤K-5 ∧ h452CombinedGapBill j 346≤M-41) :
    ClockBudget 3074958752 (P++[2*h+5,K-5,M-41,F+16*C+64*J+831]) := by
  obtain ⟨Prior,Don,Odd⟩ := Wire
  have P0 : (P++[2*h+5]).dropLast=P := by simp
  have P1 : (P++[2*h+5]).getLast?.getD 0=2*h+5 := by simp
  rw [P0] at Prior
  rw [P1] at Don Odd
  exact h452ClockBudgetFromPaidWire j _ K M _ P Prior Odd Don KO MO (by omega) Bank.1 Bank.2


theorem h452GapCombinedAtActualBank (j h K M F : Nat) (P : List Nat)
    (Wire : H452GapFullWirePaid j (P++[2*h+5]))
    (Bank : h452CombinedGapBill j 345≤K-5 ∧ h452CombinedGapBill j 346≤M-41) :
    let X := P++[2*h+5,K-5,M-41,F]
    ∀ (i : Nat) (I : i+1<X.length), h452CombinedGapBill j i≤X[i]'(by omega) := by
  intro X i I
  obtain ⟨PA,Don,_⟩ := Wire
  have P0 : (P++[2*h+5]).dropLast=P := by simp
  have P1 : (P++[2*h+5]).getLast?.getD 0=2*h+5 := by simp
  rw [P0] at PA
  rw [P1] at Don
  have PL : P.length=344 := PA.1
  have XL : X.length=348 := by simp [X,PL]
  change h452CombinedGapBill j i≤(P++[2*h+5,K-5,M-41,F])[i]
  by_cases IH : i<P.length
  · have E := (PA.2 i (by omega)).1
    rw [List.getElem_append_left IH]
    simpa only [List.getElem?_eq_getElem IH,Option.getD_some] using E
  · have H : P.length≤i := by omega
    have Q : X[i]?.getD 0=X[i]'(by omega) := by
      simp only [List.getElem?_eq_getElem (by omega : i<X.length),Option.getD_some]
    change h452CombinedGapBill j i≤X[i]'(by omega)
    rw [←Q]
    dsimp only [X]
    rw [List.getElem?_append_right H,PL]
    have Cases : i=344 ∨ i=345 ∨ i=346 := by omega
    rcases Cases with rfl | rfl | rfl
    · exact Don
    · exact Bank.1
    · exact Bank.2

-- The large C bank pays the terminal reserve by itself; the final
-- parity payer F need not have an independent magnitude lower bound.
theorem h452GapActualTerminalCredit (j F J0 : Nat) (J : 17≤j) :
    4^363+16*4^(363+(j-1))+1≤
      F+16*(224*(1024*4^(j+360))-1577056)+64*J0+831 := by
  let Q : Nat := 4^(j+360)
  have Small : 4^363≤Q := Nat.pow_le_pow_right (by decide) (by omega)
  have Qmin : 1577056≤Q := Nat.le_trans (by decide +kernel : 1577056≤4^363) Small
  have Pow : (4:Nat)^(363+(j-1))=16*Q := by
    calc
      _ = 4^((j+360)+2) := congrArg (fun n : Nat => (4:Nat)^n) (by omega)
      _ = _ := by rw [Nat.pow_add,show (4:Nat)^2=16 by decide,Nat.mul_comm]
  rw [Pow]
  change 4^363+16*(16*Q)+1≤F+16*(224*(1024*Q)-1577056)+64*J0+831
  omega

-- The full output vector is kept, so the subsequent three-round budget
-- can be checked against the actual tape rather than a prepared tape.
def H452AfterLongGap (n j : Nat) : Prop :=
  ∃ (m v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 : Nat)
    (X : List Nat) (T : List (TokL × Nat)), n < m ∧ X.length=348 ∧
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

/-- All 348 actual widths pay the long-gap execution budget. This is
a guarded machine-level bridge, not a claim that the guards recur from blank. -/
theorem bH452GuardedD2ThroughLongGap {n : Nat}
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
    H452AfterLongGap n j := by
  have En := bH452LaterD2ToFundedGap j x y z s1 s2 s3 s4 s5 s6 h g l U L R
      J LU LL LR Split Y G Floor Mark YP Deep Bottom Older Head H
  dsimp only at En
  obtain ⟨t,k,i,F,v17,W,X,L0,Time,WL,XL,Wire,Credits,Kbal,Eq,S,At⟩ := En
  obtain ⟨KO,MO,FO,MB⟩ := Credits
  have Banks := h452CombinedFinalPayers j _ _ (1216*4^(j+360)+2*x-1) h452FirstALongJ J Head Kbal MB
  have B : ClockBudget 3074958752 X := by
    rw [Eq]
    exact h452GapBudgetOfActualBank j k _ _ F _ _ _ Wire KO MO FO Banks
  have XN : X≠[] := by intro I; simp [I] at XL
  have Combined (i : Nat) (I : i+1<X.length) : h452CombinedGapBill j i≤X[i]'(by omega) := by
    subst X
    exact h452GapCombinedAtActualBank j k _ _ _ _ Wire Banks i I
  have Term : 4^363+16*4^(363+(j-1))+1≤X[347]'(by omega)+3074958752*4^347 := by
    subst X
    have PL : ((i::W).reverse.map (fun v => 2*v+3)).length=344 := by simp [WL]
    apply Nat.le_trans (h452GapActualTerminalCredit j F h452FirstALongJ J)
    apply Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_right _ _)
    simp only [List.getElem_append_right (by omega : ((i::W).reverse.map (fun v => 2*v+3)).length≤347),
      PL, show (347:Nat)-344=3 by decide,List.getElem_cons_succ,List.getElem_cons_zero]
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,T,Out⟩ :=
    bH452RunFromGapEntry X L0 XN B S At
  have Inherited (i : Nat) (I : i+1<X.length) :=
    h452GapSweepCombinedPayer j i X I (Combined i I)
  have Budget := h452LateInheritedClockBudget j X XL B Inherited
  exact ⟨_,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,X,T,by omega,XL,Budget,Inherited,
    fun _ => h452GapSweepTerminal (j-1) X XL Term,Out⟩

#print axioms h452GapCombinedAtActualBank
#print axioms h452GapActualTerminalCredit
#print axioms h452GapBudgetOfActualBank
#print axioms bH452GuardedD2ThroughLongGap
end BB6.H452
