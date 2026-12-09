import H452NextLateRestartFrame
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
theorem bH452PostBandTurn7Any {n : Nat} (a b : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mFL,(.O,0)::(.Z,2)::T,(.Z,0)::(.O,0)::(.W,2*a)::(.O,1)::(.W,2*b+1)::R⟩) :
    MacroAt (n+7) ⟨.mFL,(.O,0)::(.Z,2)::(.W,2*a+1)::(.Z,1)::T,(.Z,0)::(.O,0)::(.W,2*b)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mBR,(.O,0)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a)::(.O,1)::(.W,2*b+1)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.O,0)::(.W,2*a)::(.O,1)::(.W,2*b+1)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.Z,0)::(.W,2*a)::(.O,1)::(.W,2*b+1)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mBR,(.O,1)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,2*a)::(.O,1)::(.W,2*b+1)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,0)::(.Z,1)::T,(.W,2*a)::(.O,1)::(.W,2*b+1)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mBR,(.W,2*a+1)::(.Z,1)::T,(.O,2)::(.W,2*b+1)::R⟩ := .next H5 (by simp [stepMacro,pushWL,pushZ1L,pushOL,pushOR,Nat.add_assoc] <;> split <;> simp_all <;> omega)
  exact .next H6 (by core_step)

#print axioms bH452PostBandTurn7Any

theorem bH452PostBandTurnLastAny {n : Nat} (a : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mFL,(.O,0)::(.Z,2)::T,(.Z,0)::(.O,0)::(.W,2*a)::[]⟩) :
    MacroAt (n+7) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::T,[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mBR,(.O,0)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.O,0)::(.W,2*a)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.Z,0)::(.W,2*a)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mBR,(.O,1)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,2*a)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,0)::(.Z,1)::T,(.W,2*a)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mBR,(.W,2*a+1)::(.Z,1)::T,(.O,0)::[]⟩ := .next H5 (by simp [stepMacro,pushWL,pushZ1L,pushOL,pushOR,Nat.add_assoc] <;> split <;> simp_all <;> omega)
  exact .next H6 (by core_step)

#print axioms bH452PostBandTurnLastAny




/-- The last round puts a W2 on the right, second from the far end.
The generic turn proof assumed it was at least W4; the literal
seven-call rule also handles this lower case. -/
theorem bH452LateTurnAllWithW2 {n : Nat} (a : Nat) (W : List Nat)
    (T : List (TokL × Nat))
    (H : MacroAt n
      ⟨.mFL,(.O,0)::(.Z,2)::T,
        (.Z,0)::(.O,0)::(.W,2*a+2)::corePack (W.map (fun b => 2*b+3)++[1])⟩) :
    MacroAt (n+7*(W.length+2))
      ⟨.mAR,(.O,0)::(.Z,0)::(.W,1)::(.Z,1)::
        NormalizeTurn.h452PostBandTurnStack ((a::W).reverse) T,[]⟩ := by
  induction W generalizing n a T with
  | nil =>
    have E : 2*(a+1)=2*a+2 := by omega
    have H0 : MacroAt n ⟨.mFL,(.O,0)::(.Z,2)::T,
        (.Z,0)::(.O,0)::(.W,2*(a+1))::(.O,1)::(.W,2*0+1)::[]⟩ := by
      simpa only [E,corePack,List.map_nil,List.nil_append,Nat.mul_zero,Nat.zero_add] using H
    have C := bH452PostBandTurn7Any (a+1) 0 T [] H0
    have D := bH452PostBandTurnLastAny 0 ((.W,2*(a+1)+1)::(.Z,1)::T) C
    simpa only [NormalizeTurn.h452PostBandTurnStack,List.reverse_singleton,List.foldr_cons,
      List.foldr_nil,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.reduceMul,Nat.add_assoc,
      Nat.reduceAdd,E] using D
  | cons b W ih =>
    have C := NormalizeTurn.bH452PostBandTurn7 a b T
      (corePack (W.map (fun b => 2*b+3)++[1])) H
    have D := ih b ((.W,2*a+3)::(.Z,1)::T) C
    simpa only [List.reverse_cons,List.length_cons,NormalizeTurn.h452PostBandTurnStack,
      List.foldr_append,List.foldr_cons,List.foldr_nil,
      show n+7+7*(W.length+2)=n+7*(W.length+1+2) by omega] using D

theorem h452LateThirdOldWidths (k : Nat) :
    clockSweep (256*4^k-4) [256*4^k-3,17]=[1,1024*4^k+1] ∧
    ¬ClockBudget (258*4^k-4) [256*4^k-3,17] := by
  have P : 1≤(4:Nat)^k := Nat.one_le_pow _ _ (by decide)
  constructor
  · simp only [clockSweep,List.cons.injEq,and_true]
    constructor <;> omega
  · intro H
    have C := H.2.1
    omega

def h452LateWideTurnStack (W : List Nat) (T : List (TokL × Nat)) :=
  W.foldr (fun a L => (.W,2*a+1)::(.Z,1)::L) T

/-- Literal rotation at parity only, including the W2 width that the
last repair round is designed to create. -/
theorem bH452LateTurnAllAny {n : Nat} (a : Nat) (W : List Nat) (T : List (TokL × Nat))
    (H : MacroAt n
      ⟨.mFL,(.O,0)::(.Z,2)::T,
        (.Z,0)::(.O,0)::(.W,2*a)::corePack (W.map (fun b => 2*b+1))⟩) :
    MacroAt (n+7*(W.length+1))
      ⟨.mAR,(.O,0)::(.Z,0)::h452LateWideTurnStack ((a::W).reverse) T,[]⟩ := by
  induction W generalizing n a T with
  | nil => exact bH452PostBandTurnLastAny a T H
  | cons b W ih =>
    have C := bH452PostBandTurn7Any a b T (corePack (W.map (fun b => 2*b+1))) H
    have D := ih b ((.W,2*a+1)::(.Z,1)::T) C
    simpa only [List.reverse_cons,List.length_cons,h452LateWideTurnStack,
      List.foldr_append,List.foldr_cons,List.foldr_nil,
      show n+7+7*(W.length+1)=n+7*(W.length+1+1) by omega] using D

theorem h452LateTurnOddAfterDebit (k : Nat) (R : List Nat) (E : k%2=0)
    (B : ClockBudget k R) : ∀ w∈clockSweep k R, w%2=1 := by
  have K : ClockBudget 0 (clockSweep k R) :=
    clockBudgetSweep k 0 R E (by simpa only [Nat.add_zero] using B)
  intro w H
  exact h452BudgetAllOdd 0 _ K w H

theorem bH452LateEndOfSweepThroughTurnAny {n : Nat} (a b p : Nat) (R : List Nat)
    (N : R≠[]) (B : ClockBudget 240 R)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+18)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,0)::(.O,1)::[],
      oddRelayFeed ((2*p+61)::R)⟩) :
    let V := ((2*p+1)::clockSweep 240 R).map (fun w => (w-1)/2)
    MacroAt (n+(1080*4^R.length+14)+7*(R.length+2))
      ⟨.mAR,(.O,0)::(.Z,0)::h452LateWideTurnStack (((a+1)::V).reverse)
        [(.W,2*b+1),(.Z,1),(.W,1),(.O,1)],[]⟩ := by
  let U := (2*p+1)::clockSweep 240 R
  let V := U.map (fun v => (v-1)/2)
  have Eq : V.map (fun v => 2*v+1)=U := by
    change (U.map (fun v => (v-1)/2)).map (fun v => 2*v+1)=_
    rw [List.map_map]
    conv => rhs; rw [←List.map_id U]
    apply List.map_congr_left
    intro w M
    have E : w%2=1 := by
      rcases List.mem_cons.mp M with rfl | M
      · omega
      · exact h452LateTurnOddAfterDebit 240 R (by decide) B w M
    change 2*((w-1)/2)+1=w
    omega
  have T0 := bH452NormalizeEndOfSweepToTurn a b p R N B H
  have EU : V.map (fun v => 2*v+1)=(2*p+1)::clockSweep 240 R := Eq
  rw [←EU] at T0
  have Q : 2*(a+1)=2*a+2 := by omega
  have T := bH452LateTurnAllAny (a+1) V [(.W,2*b+1),(.Z,1),(.W,1),(.O,1)]
    (by simpa only [Q] using T0)
  have LV : V.length=R.length+1 := by simp [V,U,clockSweep_length]
  simpa only [LV,show ∀ x : Nat, x+1+1=x+2 by omega] using T

#print axioms bH452LateEndOfSweepThroughTurnAny
#print axioms bH452LateTurnAllAny
#print axioms bH452LateTurnAllWithW2
#print axioms h452LateThirdOldWidths
end BB6.H452
