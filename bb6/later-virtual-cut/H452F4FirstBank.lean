import H452F4EndBudget
import H452F4LeftBudget
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def h452UpperCarry (h w : Nat) (T : List (TokL × Nat)) : List (TokL × Nat) :=
  (.Z,0)::(.W,2*h+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,w)::T

def H452FirstBankGoal (n j x : Nat) (Pay : List Nat → Prop := fun _ => True) (Carry : (List (TokL × Nat)) → Nat → Prop := fun _ _ => True) : Prop :=
  ∃ (t e f h w : Nat) (T : List (TokL × Nat)), n≤t ∧ e%2=1 ∧ f%2=1 ∧
    100000000000*4^350-44642304≤e ∧ e+1=1048576*4^(j+360)-h452UpperEDebt ∧ H452ElevenTail h w T Pay Carry ∧
    MacroAt t
      ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,448*4^(j+360)+2*x-14522)::h452UpperCarry h w T,
       (.Z,0)::(.O,0)::(.W,8192*4^(j+360)-43805)::
       corePack [24576*4^(j+360)-208753,229376*4^(j+360)-1577057,
         11,39040273408*4^349-11132929,e,f]⟩

theorem bH452FirstBankFromExact {Pay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop} (n j x : Nat) (A B : List Nat)
    (H : H452F4RefinedGoal n A B Pay Carry)
    (L : A.getLast?.getD 0=2340267520*4^343+448*4^(j+360)+2*x+3)
    (R : let V := clockSweep 148 (clockSweep (256*(4^344-1)) (clockSweep (2340267456*4^345) B))
      V[0]?.getD 0=8192*4^(j+360)-209 ∧
      V[1]?.getD 0=24576*4^(j+360)-34369 ∧
      V[2]?.getD 0=229376*4^(j+360)-879521 ∧ V[3]?.getD 0=2790155 ∧
      V[4]?.getD 0=39040273408*4^349+27647 ∧
      (V[5]?.getD 0)%2=1 ∧ 100000000000*4^350≤V[5]?.getD 0 ∧
      (V[6]?.getD 0)%2=1 ∧
      V[5]?.getD 0-44642304+1=1048576*4^(j+360)-h452UpperEDebt) :
    H452FirstBankGoal n j x Pay Carry := by
  obtain ⟨t,a,b,p,r,U,S,Tm,LS,NS,Head,Tail,Shape,At⟩ := H
  let V := (2*r+7)::clockSweep 592 S
  have LR : V.length=7 := by simp [V,clockSweep_length,LS]
  change V= _ at Tail
  rw [←Tail] at R
  let e := V[5]?.getD 0
  let f := V[6]?.getD 0
  let N := (4:Nat)^(j+360)
  let ra := 8192*N-209
  let rb := 24576*N-34369
  let rc := 229376*N-879521
  let rd := (39040273408:Nat)*4^349+27647
  have Lst : V=[ra,rb,rc,2790155,rd,e,f] := by
    apply List.ext_getElem
    · exact LR
    intro i I J
    have I' : i<7 := by omega
    have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    have H := List.getElem?_eq_getElem I
    rcases E with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [H,Option.getD_some,List.getElem_cons_zero,List.getElem_cons_succ,ra,rb,rc,rd,N] using R.1
    · simpa only [H,Option.getD_some,List.getElem_cons_zero,List.getElem_cons_succ,ra,rb,rc,rd,N] using R.2.1
    · simpa only [H,Option.getD_some,List.getElem_cons_zero,List.getElem_cons_succ,ra,rb,rc,rd,N] using R.2.2.1
    · simpa only [H,Option.getD_some,List.getElem_cons_zero,List.getElem_cons_succ,ra,rb,rc,rd,N] using R.2.2.2.1
    · simpa only [H,Option.getD_some,List.getElem_cons_zero,List.getElem_cons_succ,ra,rb,rc,rd,N] using R.2.2.2.2.1
    · simp [e,H]
    · simp [f,H]
  have Ns : 1000000≤N :=
    Nat.le_trans (by decide +kernel : 1000000≤4^360)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have B0 : ClockBudget 43596 [ra,rb,rc,2790155,rd,e,f] := by
    simp only [ClockBudget.eq_3,ClockBudget.eq_2]
    have K4 : rd%2=1 ∧ 11160577≤rd := by dsimp only [rd]; decide +kernel
    have K5 : 44642305≤e := by
      have T := R.2.2.2.2.2.2.1
      have E : 44642305≤100000000000*4^350 := by decide +kernel
      exact Nat.le_trans E T
    have OE : e%2=1 := R.2.2.2.2.2.1
    have OF : f%2=1 := R.2.2.2.2.2.2.2.1
    dsimp only [ra,rb,rc]
    refine ⟨?_,by omega,?_,by omega,?_,by omega,by decide,by decide,K4.1,K4.2,OE,K5,OF⟩ <;> omega
  have W := h452F4LeftWidth j x p A L Head
  change 2*p+14=448*N+2*x+10 at W
  let pp := p-7259
  have P0 : 2*p+14=2*pp+14532 := by dsimp only [pp]; omega
  have P1 : 2*pp=448*N+2*x-14522 := by omega
  let L' := (.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::U
  have At0 : MacroAt t ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*pp+14532)::L',
        (.Z,0)::(.O,0)::(.W,ra)::corePack [rb,rc,2790155,rd,e,f]⟩ := by
    change (2*r+7)::clockSweep 592 S=_ at Lst
    obtain ⟨A0,R0⟩ := List.cons.inj Lst
    rw [←P0,←A0,←R0]
    exact At
  have C := bH452NormalizeFirstFour pp ra rb rc [rd,e,f] L' (by simp) B0 At0
  refine ⟨t+7266*fFourCount 5,e-44642304,f+178569216,a,2*b+6,(.Z,0)::(.W,0)::U,by omega,?_,?_,?_,?_,Shape,?_⟩
  · have E : e%2=1 := R.2.2.2.2.2.1
    have G : 44642304≤e := by
      exact Nat.le_trans (by decide +kernel : 44642304≤100000000000*4^350) R.2.2.2.2.2.2.1
    omega
  · have H : f%2=1 := R.2.2.2.2.2.2.2.1
    omega
  · exact Nat.sub_le_sub_right R.2.2.2.2.2.2.1 _
  · exact R.2.2.2.2.2.2.2.2
  · rw [P1] at C
    simpa only [List.length_cons,List.length_nil,Nat.reduceAdd,ra,rb,rc,rd,N,L',h452UpperCarry,clockSweep.eq_3,clockSweep.eq_2,
      Nat.sub_sub,Nat.reduceMul] using C

#print axioms bH452FirstBankFromExact
end BB6.H452
