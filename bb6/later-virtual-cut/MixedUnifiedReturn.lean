import UnifiedMixedSuffix5
namespace BB6.H452
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
section
theorem bH452PostBandPull11 {n : Nat} (a b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.W,2*c+2)::(.O,1)::R⟩) :
    MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,2*b+3)::T,(.W,2*a+2)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.O,2)::(.W,2*c+1)::(.O,1)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.W,0)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.W,2*a+2)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*b+2)::T,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*b+2)::T,(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,0)::(.W,2*b+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+2)::T,(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+2)::T,(.Z,1)::(.W,2*a+2)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,1)::(.W,2*b+2)::T,(.O,0)::(.Z,1)::(.W,2*a+2)::(.O,1)::(.W,2*c+1)::(.O,1)::R⟩ := .next H9 (by core_step)
  exact .next H10 (by core_step)

#print axioms bH452PostBandPull11

theorem bH452PostBandTurn7 {n : Nat} (a b : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mFL,(.O,0)::(.Z,2)::T,(.Z,0)::(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩) :
    MacroAt (n+7) ⟨.mFL,(.O,0)::(.Z,2)::(.W,2*a+3)::(.Z,1)::T,(.Z,0)::(.O,0)::(.W,2*b+2)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mBR,(.O,0)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mBR,(.O,1)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,0)::(.Z,1)::T,(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mBR,(.W,2*a+3)::(.Z,1)::T,(.O,2)::(.W,2*b+3)::R⟩ := .next H5 (by simp [stepMacro,pushWL,pushZ1L,pushOL,pushOR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> split <;> simp_all <;> omega)
  exact .next H6 (by core_step)

#print axioms bH452PostBandTurn7

theorem bH452PostBandTurnLast {n : Nat} (a : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mFL,(.O,0)::(.Z,2)::T,(.Z,0)::(.O,0)::(.W,2*a+2)::[]⟩) :
    MacroAt (n+7) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::T,[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mBR,(.O,0)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.O,0)::(.W,2*a+2)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.Z,0)::(.W,2*a+2)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mBR,(.O,1)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,2*a+2)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,0)::(.Z,1)::T,(.W,2*a+2)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mBR,(.W,2*a+3)::(.Z,1)::T,(.O,0)::[]⟩ := .next H5 (by simp [stepMacro,pushWL,pushZ1L,pushOL,pushOR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> split <;> simp_all <;> omega)
  exact .next H6 (by core_step)

#print axioms bH452PostBandTurnLast

end

section

def h452PostBandPullSlots (W : List Nat) (T : List (TokL × Nat)) :=
  W.foldr (fun b L => (.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::L) T

def h452PostBandPullData : Nat → Nat → List (TokR × Nat) → List Nat →
    Nat × Nat × List (TokR × Nat)
  | a,c,R,[] => (a,c,R)
  | a,c,R,b::W => h452PostBandPullData (b+1) a ((.W,2*c+1)::(.O,1)::R) W

/-- Move a whole paired-zero strip from left to right in exact
groups of eleven literal macro steps. -/
theorem bH452PostBandPullAll {n : Nat} (a c : Nat) (W : List Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+1)::h452PostBandPullSlots W T,
      (.W,2*c+2)::(.O,1)::R⟩) :
    let (b,d,S) := h452PostBandPullData a c R W
    MacroAt (n+11*W.length) ⟨.mBR,(.O,1)::(.W,2*b+1)::T,(.W,2*d+2)::(.O,1)::S⟩ := by
  induction W generalizing n a c R with
  | nil => exact H
  | cons b W ih =>
    have C := bH452PostBandPull11 a b c (h452PostBandPullSlots W T) R H
    have D := ih (b+1) a ((.W,2*c+1)::(.O,1)::R) (by
      simpa only [show 2*(b+1)+1=2*b+3 by omega] using C)
    change MacroAt (n+11*((b::W).length)) _
    rw [show n+11*(b::W).length=n+11+11*W.length by simp only [List.length_cons]; omega]
    exact D

def h452PostBandTurnStack (W : List Nat) (T : List (TokL × Nat)) :=
  W.foldr (fun a L => (.W,2*a+3)::(.Z,1)::L) T

/-- Rotate all right widths back to the left. The last width
uses a different terminal step and leaves exactly empty right. -/
theorem bH452PostBandTurnAll {n : Nat} (a : Nat) (W : List Nat) (T : List (TokL × Nat))
    (H : MacroAt n ⟨.mFL,(.O,0)::(.Z,2)::T,
      (.Z,0)::(.O,0)::(.W,2*a+2)::corePack (W.map (fun b => 2*b+3))⟩) :
    MacroAt (n+7*(W.length+1))
      ⟨.mAR,(.O,0)::(.Z,0)::h452PostBandTurnStack ((a::W).reverse) T,[]⟩ := by
  induction W generalizing n a T with
  | nil => exact bH452PostBandTurnLast a T H
  | cons b W ih =>
    have C := bH452PostBandTurn7 a b T (corePack (W.map (fun b => 2*b+3))) H
    have D := ih b ((.W,2*a+3)::(.Z,1)::T) C
    simpa only [List.reverse_cons,List.length_cons,h452PostBandTurnStack,List.foldr_append,List.foldr_cons,
      List.foldr_nil,show n+7+7*(W.length+1)=n+7*(W.length+1+1) by omega] using D

#print axioms bH452PostBandPullAll
#print axioms bH452PostBandTurnAll
end
section
theorem bH452PostBandPullToTurn {n : Nat} (a b : Nat) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,0)::(.O,0)::[],(.W,2*a+4)::(.O,1)::(.W,2*b+3)::R⟩) :
    MacroAt (n+21) ⟨.mFL,(.O,0)::(.Z,2)::(.W,1)::(.O,1)::[],(.Z,0)::(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,0)::(.O,0)::[],(.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::[],(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::[],(.Z,1)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,1)::(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mBR,(.O,1)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mCL,(.O,1)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mEL,(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mCL,(.O,0)::[],(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mBR,[],(.O,1)::(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mAR,(.O,0)::(.W,0)::[],(.O,1)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mFL,(.O,0)::(.W,0)::[],(.Z,0)::(.O,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mBR,(.O,2)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::[],(.O,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::[],(.Z,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H16 (by core_step)
  have H18 : MacroAt (n+18) ⟨.mBR,(.O,3)::[],(.O,0)::(.Z,0)::(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H17 (by core_step)
  have H19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H18 (by core_step)
  have H20 : MacroAt (n+20) ⟨.mBR,(.W,1)::(.O,1)::[],(.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*b+3)::R⟩ := .next H19 (by core_step)
  exact .next H20 (by core_step)

#print axioms bH452PostBandPullToTurn

theorem bH452PostBandEmptyToTall {n : Nat} (a b c : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,[]⟩) :
    MacroAt (n+50) ⟨.mBR,(.O,2)::(.W,2*a+3)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mBR,(.O,1)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mCL,(.O,1)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,0)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.W,0)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*a+2)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.W,0)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*a+2)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.Z,0)::(.W,0)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,0)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,0)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.Z,1)::(.W,0)::[]⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.Z,1)::(.W,0)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,0)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,2)::[]⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,0)::(.O,1)::[]⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,1)::(.O,1)::[]⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,1)::(.O,1)::[]⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,1)::[]⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.Z,0)::(.O,0)::[]⟩ := .next H16 (by core_step)
  have H18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::[]⟩ := .next H17 (by core_step)
  have H19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::[]⟩ := .next H18 (by core_step)
  have H20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,[]⟩ := .next H19 (by core_step)
  have H21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::[]⟩ := .next H20 (by core_step)
  have H22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,[]⟩ := .next H21 (by core_step)
  have H23 : MacroAt (n+23) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,[]⟩ := .next H22 (by core_step)
  have H24 : MacroAt (n+24) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::[]⟩ := .next H23 (by core_step)
  have H25 : MacroAt (n+25) ⟨.mEL,(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,0)::[]⟩ := .next H24 (by core_step)
  have H26 : MacroAt (n+26) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,1)::[]⟩ := .next H25 (by core_step)
  have H27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,1)::[]⟩ := .next H26 (by core_step)
  have H28 : MacroAt (n+28) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,[]⟩ := .next H27 (by core_step)
  have H29 : MacroAt (n+29) ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,[]⟩ := .next H28 (by core_step)
  have H30 : MacroAt (n+30) ⟨.mCL,(.O,1)::(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::[]⟩ := .next H29 (by core_step)
  have H31 : MacroAt (n+31) ⟨.mEL,(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,0)::[]⟩ := .next H30 (by core_step)
  have H32 : MacroAt (n+32) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,2)::[]⟩ := .next H31 (by core_step)
  have H33 : MacroAt (n+33) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.W,2)::[]⟩ := .next H32 (by core_step)
  have H34 : MacroAt (n+34) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.W,2)::[]⟩ := .next H33 (by core_step)
  have H35 : MacroAt (n+35) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.Z,0)::(.W,2)::[]⟩ := .next H34 (by core_step)
  have H36 : MacroAt (n+36) ⟨.mBR,(.O,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2)::[]⟩ := .next H35 (by core_step)
  have H37 : MacroAt (n+37) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,2)::[]⟩ := .next H36 (by core_step)
  have H38 : MacroAt (n+38) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.Z,1)::(.W,2)::[]⟩ := .next H37 (by core_step)
  have H39 : MacroAt (n+39) ⟨.mBR,(.O,1)::(.W,2*a+1)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.Z,1)::(.W,2)::[]⟩ := .next H38 (by core_step)
  have H40 : MacroAt (n+40) ⟨.mBR,(.O,1)::(.W,2*a+2)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,2)::[]⟩ := .next H39 (by core_step)
  have H41 : MacroAt (n+41) ⟨.mCL,(.O,1)::(.W,2*a+2)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,2)::(.W,1)::[]⟩ := .next H40 (by core_step)
  have H42 : MacroAt (n+42) ⟨.mEL,(.W,2*a+2)::(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,0)::(.O,1)::(.W,1)::[]⟩ := .next H41 (by core_step)
  have H43 : MacroAt (n+43) ⟨.mEL,(.Z,1)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,2*a+3)::(.O,1)::(.W,1)::[]⟩ := .next H42 (by core_step)
  have H44 : MacroAt (n+44) ⟨.mAR,(.O,0)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.W,2*a+3)::(.O,1)::(.W,1)::[]⟩ := .next H43 (by core_step)
  have H45 : MacroAt (n+45) ⟨.mFL,(.O,0)::(.W,2*b+3)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,1)::[]⟩ := .next H44 (by core_step)
  have H46 : MacroAt (n+46) ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,1)::[]⟩ := .next H45 (by core_step)
  have H47 : MacroAt (n+47) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,2*a+3)::(.O,1)::(.W,1)::[]⟩ := .next H46 (by core_step)
  have H48 : MacroAt (n+48) ⟨.mAR,(.O,0)::(.W,2*a+4)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,1)::(.W,1)::[]⟩ := .next H47 (by core_step)
  have H49 : MacroAt (n+49) ⟨.mFL,(.O,0)::(.W,2*a+4)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.Z,0)::(.O,0)::(.W,1)::[]⟩ := .next H48 (by core_step)
  exact .next H49 (by core_step)

#print axioms bH452PostBandEmptyToTall

theorem bH452PostBandBetweenTalls {n : Nat} (a b c : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+2)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,6)::[]⟩) :
    MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*a+2)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,5)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+2)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.O,2)::(.W,5)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+2)::(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,0)::(.O,1)::(.W,5)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,2*a+3)::(.O,1)::(.W,5)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*c+3)::(.Z,1)::T,(.W,2*b+2)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,5)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*c+3)::(.Z,1)::T,(.O,0)::(.W,2*b+2)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,5)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*c+3)::(.Z,1)::T,(.Z,0)::(.W,2*b+2)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,5)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*c+2)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,2*b+2)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,5)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.W,2*b+2)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,5)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mBR,(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,2*a+3)::(.O,1)::(.W,5)::[]⟩ := .next H8 (by simp [stepMacro,pushWL,pushZ1L,pushOL,pushOR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> split <;> simp_all <;> omega)
  have H10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.W,2*a+3)::(.O,1)::(.W,5)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*a+3)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.O,1)::(.W,5)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*a+3)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.Z,0)::(.O,0)::(.W,5)::[]⟩ := .next H11 (by core_step)
  exact .next H12 (by core_step)

#print axioms bH452PostBandBetweenTalls

theorem bH452PostBandLastTallToDonor {n : Nat} (a b c : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.W,10)::[]⟩) :
    MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.W,1)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,9)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+1)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.O,2)::(.W,9)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+1)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.W,0)::(.O,1)::(.W,9)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.W,2*a+2)::(.O,1)::(.W,9)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,9)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*b+2)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,9)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*b+2)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,9)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,9)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,9)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.Z,1)::(.W,2*a+2)::(.O,1)::(.W,9)::[]⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.O,0)::(.Z,1)::(.W,2*a+2)::(.O,1)::(.W,9)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.W,2*a+2)::(.O,1)::(.W,9)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.O,2)::(.W,2*a+1)::(.O,1)::(.W,9)::[]⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,(.W,0)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,9)::[]⟩ := .next H12 (by core_step)
  exact .next H13 (by core_step)

#print axioms bH452PostBandLastTallToDonor

end

section
/-- The two singleton tall cores and their fixed connectors
return the first three rolled widths to a regular D2 entrance. -/
theorem bH452PostBandEmptyToDonor {n : Nat} (a b c : Nat) (T : List (TokL × Nat))
    (H : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+3)::(.Z,1)::
      (.W,2*c+3)::(.Z,1)::T,[]⟩) :
    MacroAt (n+183) ⟨.mEL,(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::T,
      [(.W,1),(.O,1),(.W,2*a+1),(.O,1),(.W,9)]⟩ := by
  have H0 := bH452PostBandEmptyToTall a b c T H
  have C0 := bBuriedFloorTallCore (2*a+1) 1 [] ((.O,0)::(.W,2*b+2)::(.Z,1)::(.W,2*c+3)::(.Z,1)::T)
    (by change (1:Nat)%2=1; decide : ClockBudget 4 [1]) H0
  have H1 := bH452PostBandBetweenTalls a b c T C0
  have C1 := bBuriedFloorTallCore (2*a) 5 [] ((.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::T)
    (by change (5:Nat)%2=1; decide : ClockBudget 4 [5]) H1
  have H2 := bH452PostBandLastTallToDonor a b c T C1
  simpa only [List.length_nil,coreCount,show n+50+53+13+53+14=n+183 by omega] using H2

#print axioms bH452PostBandEmptyToDonor
end

section
/-- From the end of the left-strip transfer, the remaining right
packet rotates to a D2 entrance. The size of that packet is not
bounded in this theorem. -/
theorem bH452PostBandPullExitToDonor {n : Nat} (a b p q c : Nat) (W S : List Nat)
    (E : (a::b::W).reverse=p::q::c::S)
    (H : MacroAt n ⟨.mBR,[(.O,1),(.W,0),(.O,0)],
      (.W,2*a+4)::(.O,1)::(.W,2*b+3)::corePack (W.map (fun b => 2*b+3))⟩) :
    MacroAt (n+218+7*W.length)
      ⟨.mEL,(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::
        h452PostBandTurnStack S [(.W,1),(.O,1)],
      [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
  have C := bH452PostBandPullToTurn a b (corePack (W.map (fun b => 2*b+3))) H
  have F := bH452PostBandTurnAll a (b::W) [(.W,1),(.O,1)] C
  rw [E] at F
  have G := bH452PostBandEmptyToDonor p q c (h452PostBandTurnStack S [(.W,1),(.O,1)]) F
  simpa only [List.length_cons,show n+21+7*(W.length+1+1)+183=n+218+7*W.length by omega] using G

#print axioms bH452PostBandPullExitToDonor
end
section
theorem bH452PostBandLastPull {n : Nat} (a b : Nat) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*b+4)::(.O,1)::R⟩) :
    MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,0)::[],(.W,2*a+4)::(.O,1)::(.W,2*b+3)::(.O,1)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,2*b+3)::(.O,1)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*b+3)::(.O,1)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*a+4)::(.O,1)::(.W,2*b+3)::(.O,1)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*b+3)::(.O,1)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*b+3)::(.O,1)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*b+3)::(.O,1)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,1)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*b+3)::(.O,1)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::[],(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*b+3)::(.O,1)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::[],(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*b+3)::(.O,1)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,2)::[],(.O,0)::(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*b+3)::(.O,1)::R⟩ := .next H9 (by core_step)
  exact .next H10 (by core_step)

#print axioms bH452PostBandLastPull

end

section
/-- The special terminal pull and both rotations rejoin D2 with
the exact recycled clock and arbitrary right-strip length. -/
theorem bH452PostBandLast11ToDonor {n : Nat} (a b p q c : Nat) (W S : List Nat)
    (E : (a::b::W).reverse=p::q::c::S)
    (H : MacroAt n ⟨.mBR,[(.O,1),(.W,2*a+3),(.Z,0),(.W,0),(.Z,0),(.O,0)],
      (.W,2*b+4)::corePack (W.map (fun b => 2*b+3))⟩) :
    MacroAt (n+229+7*W.length)
      ⟨.mEL,(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::
        h452PostBandTurnStack S [(.W,1),(.O,1)],
      [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
  cases W with
  | nil => simp at E
  | cons w W =>
    have C := bH452PostBandLastPull a b ((.W,2*w+3)::corePack (W.map (fun b => 2*b+3))) H
    have D := bH452PostBandPullExitToDonor a b p q c (w::W) S E C
    simpa only [show n+11+218+7*(w::W).length=n+229+7*(w::W).length by omega] using D

#print axioms bH452PostBandLast11ToDonor
end

section
/-- Join both arbitrarily long literal passes and the fixed
terminal corridor. The only arithmetic hypotheses name the actual
strip coordinates, not any unproved execution. -/
theorem bH452PostBandRotateToDonor {n : Nat}
    (a c b d p q z : Nat) (L W S : List Nat) (R : List (TokR × Nat))
    (E : h452PostBandPullData a c R L=
      (b+1,d+1,match W with | [] => [] | w::W => (.W,2*w+3)::corePack (W.map (fun b => 2*b+3))))
    (Rev : (b::d::W).reverse=p::q::z::S)
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+1)::
        h452PostBandPullSlots L [(.Z,0),(.W,0),(.Z,0),(.O,0)],
        (.W,2*c+2)::(.O,1)::R⟩) :
    MacroAt (n+11*L.length+229+7*W.length)
      ⟨.mEL,(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*z+2)::(.Z,1)::
        h452PostBandTurnStack S [(.W,1),(.O,1)],
      [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
  have C := bH452PostBandPullAll a c L [(.Z,0),(.W,0),(.Z,0),(.O,0)] R H
  rw [E] at C
  cases W with
  | nil => simp at Rev
  | cons w W =>
    have D := bH452PostBandLast11ToDonor b d p q z (w::W) S Rev (by
      simpa only [corePack,List.map_cons,show 2*(b+1)+1=2*b+3 by omega,
        show 2*(d+1)+2=2*d+4 by omega] using C)
    exact D

#print axioms bH452PostBandRotateToDonor
end

section
def h452PostBandOddSlots (R : List Nat) := R.map (fun x => 2*x+3)

def h452PostBandPullLogical : Nat → Nat → List Nat → List Nat → Nat × Nat × List Nat
  | a,c,R,[] => (a,c,R)
  | a,c,R,b::W => h452PostBandPullLogical (b+1) a ((c-1)::R) W

/-- A positive first and second carry ensure each slot rotated to
the right remains an odd width of at least three. -/
theorem bH452PostBandPullLogicalAll {n : Nat} (a c : Nat) (W R : List Nat)
    (T : List (TokL × Nat)) (A : 1≤a) (B : 1≤c) (N : R≠[])
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+1)::h452PostBandPullSlots W T,
      (.W,2*c+2)::corePack (h452PostBandOddSlots R)⟩) :
    let (b,d,S) := h452PostBandPullLogical a c R W
    1≤b ∧ 1≤d ∧ S.length=R.length+W.length ∧
      MacroAt (n+11*W.length)
        ⟨.mBR,(.O,1)::(.W,2*b+1)::T,(.W,2*d+2)::corePack (h452PostBandOddSlots S)⟩ := by
  induction W generalizing n a c R with
  | nil => exact ⟨A,B,rfl,H⟩
  | cons b W ih =>
    cases R with
    | nil => exact (N rfl).elim
    | cons h R =>
      have C := bH452PostBandPull11 a b c (h452PostBandPullSlots W T)
        ((.W,2*h+3)::corePack (h452PostBandOddSlots R)) H
      have E : 2*(c-1)+3=2*c+1 := by omega
      have D := ih (b+1) a ((c-1)::h::R) (by omega) A (by simp) (by
        simpa only [h452PostBandOddSlots,List.map_cons,corePack,E,
          show 2*(b+1)+1=2*b+3 by omega] using C)
      cases V : h452PostBandPullLogical (b+1) a ((c-1)::h::R) W with
      | mk d S =>
        cases S with
        | mk e S =>
          rw [V] at D
          obtain ⟨DA,DB,DL,DH⟩ := D
          change (let (u,v,L) := h452PostBandPullLogical (b+1) a ((c-1)::h::R) W
            1≤u ∧ 1≤v ∧ L.length=(h::R).length+(b::W).length ∧ _) 
          rw [V]
          dsimp only
          refine ⟨DA,DB,by simp only [List.length_cons] at DL ⊢; omega,?_⟩
          simpa only [show n+11+11*W.length=n+11*(b::W).length by simp only [List.length_cons]; omega] using DH

/-- The suffix after the fixed mixed band returns to D2 from
any positive paired-zero strip and any nonempty right packet
of odd widths at least three. -/
theorem bH452PostBandLogicalReturn {n : Nat} (a c : Nat) (W R : List Nat)
    (A : 1≤a) (B : 1≤c) (N : R≠[])
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+1)::
        h452PostBandPullSlots W [(.Z,0),(.W,0),(.Z,0),(.O,0)],
        (.W,2*c+2)::corePack (h452PostBandOddSlots R)⟩) :
    ∃ (p q z : Nat) (S : List Nat),
      MacroAt (n+18*W.length+229+7*R.length)
        ⟨.mEL,(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*z+2)::(.Z,1)::
          h452PostBandTurnStack S [(.W,1),(.O,1)],
          [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
  have C := bH452PostBandPullLogicalAll a c W R [(.Z,0),(.W,0),(.Z,0),(.O,0)] A B N H
  cases E : h452PostBandPullLogical a c R W with
  | mk b P =>
    cases P with
    | mk d S =>
      rw [E] at C
      obtain ⟨BH,DH,LS,HH⟩ := C
      have L3 : ((b-1)::(d-1)::S).reverse.length≥3 := by
        have L : 1≤R.length := by cases R <;> simp_all
        simp only [List.length_reverse,List.length_cons]
        omega
      cases Z : ((b-1)::(d-1)::S).reverse with
      | nil => simp [Z] at L3
      | cons p V =>
        cases V with
        | nil => simp [Z] at L3
        | cons q V =>
          cases V with
          | nil => simp [Z] at L3
          | cons z U =>
            have AD : 2*(b-1)+3=2*b+1 := by omega
            have BD : 2*(d-1)+4=2*d+2 := by omega
            have F := bH452PostBandLast11ToDonor (b-1) (d-1) p q z S U Z (by
              simpa only [AD,BD,h452PostBandOddSlots] using HH)
            refine ⟨p,q,z,U,?_⟩
            rw [show n+11*W.length+229+7*S.length=n+18*W.length+229+7*R.length by omega] at F
            exact F

#print axioms bH452PostBandPullLogicalAll
#print axioms bH452PostBandLogicalReturn
end

section
/-- The pull phase does not scramble the payload. On returning to the
left, its rail addresses are the old right addresses in reverse order,
the two carry registers, and then the original left widths. -/
theorem h452PostBandPullReverse (a c : Nat) (R W : List Nat) :
    let (b,d,S) := h452PostBandPullLogical a c R W
    ((b-1)::(d-1)::S).reverse=R.reverse++[c-1,a-1]++W := by
  induction W generalizing a c R with
  | nil => simp [h452PostBandPullLogical,List.reverse_cons,List.append_assoc]
  | cons w W ih =>
    change (let (u,v,L) := h452PostBandPullLogical (w+1) a ((c-1)::R) W;
      ((u-1)::(v-1)::L).reverse=R.reverse++[c-1,a-1]++w::W)
    simpa [List.reverse_cons,List.append_assoc] using ih (w+1) a ((c-1)::R)

theorem bH452PostBandReturnExact {n : Nat} (a c p q z : Nat) (W R U : List Nat)
    (A : 1≤a) (B : 1≤c) (N : R≠[])
    (E : R.reverse++[c-1,a-1]++W=p::q::z::U)
    (H : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+1)::
      h452PostBandPullSlots W [(.Z,0),(.W,0),(.Z,0),(.O,0)],
      (.W,2*c+2)::corePack (h452PostBandOddSlots R)⟩) :
    MacroAt (n+18*W.length+229+7*R.length)
      ⟨.mEL,(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*z+2)::(.Z,1)::
        h452PostBandTurnStack U [(.W,1),(.O,1)],
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
  have C := bH452PostBandPullLogicalAll a c W R [(.Z,0),(.W,0),(.Z,0),(.O,0)] A B N H
  have F := h452PostBandPullReverse a c R W
  cases V : h452PostBandPullLogical a c R W with
  | mk b P =>
    cases P with
    | mk d S =>
      rw [V] at C F
      obtain ⟨BH,DH,LS,HH⟩ := C
      have AD : 2*(b-1)+3=2*b+1 := by omega
      have BD : 2*(d-1)+4=2*d+2 := by omega
      have G := bH452PostBandLast11ToDonor (b-1) (d-1) p q z S U (F.trans E) (by
        simpa only [AD,BD,h452PostBandOddSlots] using HH)
      rw [show n+11*W.length+229+7*S.length=n+18*W.length+229+7*R.length by omega] at G
      exact G
#print axioms h452PostBandPullReverse
#print axioms bH452PostBandReturnExact
end
section
/-- Right packet of the mixed band, in logical coordinates, with
the physical widths stored separately by the mixed-band checker. -/
def h452MixedRightCoordinates (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 r3 : Nat)
    (R : List Nat) : List Nat :=
    [l35-1,l31-1,l29-1,l27-1,l23-1,l21-1,l19-1,l15-1,l13-1,l11-1,l7-1,l3-1,r3-1]++
      (clockSweep 1220008536 R).map (fun r => (r-3)/2)

theorem bH452PostBandMixedReturnExact {n : Nat}
    (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3 h p q z : Nat)
    (W R U : List Nat)
    (P : ∀ a ∈ [l35,l31,l29,l27,l23,l21,l19,l15,l13,l11,l7,l3,r3], 1≤a)
    (PA : 1≤l41) (PB : 1≤l37)
    (PR : ∀ b ∈ clockSweep 1220008536 R, b%2=1 ∧ 3≤b)
    (E : (h452MixedRightCoordinates l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 r3 R).reverse++
      [l37-1,l41-1]++h::W=p::q::z::U)
    (H : MacroAt n (h452PostBandMixedResult l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
      ((.Z,0)::(.W,2*h+2)::h452PostBandPullSlots W [(.Z,0),(.W,0),(.Z,0),(.O,0)]) R)) :
    MacroAt (n+18*(W.length+1)+229+7*(R.length+13))
      ⟨.mEL,(.O,1)::(.W,2*q+1)::(.O,0)::(.W,2*z+2)::(.Z,1)::
        h452PostBandTurnStack U [(.W,1),(.O,1)],
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
  let V := h452MixedRightCoordinates l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 r3 R
  have NV : V≠[] := by simp [V,h452MixedRightCoordinates]
  have VL : V.length=R.length+13 := by simp [V,h452MixedRightCoordinates] <;> omega
  have S (x : Nat) (hx : x∈[l35,l31,l29,l27,l23,l21,l19,l15,l13,l11,l7,l3,r3]) :
      2*(x-1)+3=2*x+1 := by have H := P x hx; omega
  have FR : ((clockSweep 1220008536 R).map (fun b => (b-3)/2)).map (fun b => 2*b+3)
    =clockSweep 1220008536 R := by
    rw [List.map_map]
    calc
      _ = (clockSweep 1220008536 R).map id := by
        apply List.map_congr_left
        intro b hb
        have B := PR b hb
        dsimp
        omega
      _ = _ := List.map_id _
  have D : h452PostBandOddSlots V =
    [2*l35+1,2*l31+1,2*l29+1,2*l27+1,2*l23+1,2*l21+1,2*l19+1,2*l15+1,2*l13+1,2*l11+1,
      2*l7+1,2*l3+1,2*r3+1]++clockSweep 1220008536 R := by
    simp only [V,h452MixedRightCoordinates,h452PostBandOddSlots,List.map_append,List.map_cons,List.map_nil,FR]
    have Hl35 := S l35 (by simp)
    have Hl31 := S l31 (by simp)
    have Hl29 := S l29 (by simp)
    have Hl27 := S l27 (by simp)
    have Hl23 := S l23 (by simp)
    have Hl21 := S l21 (by simp)
    have Hl19 := S l19 (by simp)
    have Hl15 := S l15 (by simp)
    have Hl13 := S l13 (by simp)
    have Hl11 := S l11 (by simp)
    have Hl7 := S l7 (by simp)
    have Hl3 := S l3 (by simp)
    have Hr3 := S r3 (by simp)
    simp only [Hl35,Hl31,Hl29,Hl27,Hl23,Hl21,Hl19,Hl15,Hl13,Hl11,Hl7,Hl3,Hr3]
  have C := bH452PostBandReturnExact l41 l37 p q z (h::W) V U PA PB NV E (by
    simpa only [D,corePack,h452PostBandPullSlots,List.foldr_cons,List.cons_append,List.nil_append,
      h452PostBandMixedResult] using H)
  simpa only [List.length_cons,VL] using C
#print axioms bH452PostBandMixedReturnExact
end
private theorem postPeelClockSweepMiddle (j b c : Nat) (A R : List Nat) :
    clockSweep j (A++b::c::R)=sweepOlderPrefix j A++
      (b-j*4^A.length)::clockSweep (4*(j*4^A.length)) (c::R) := by
  induction A generalizing j with
  | nil => simp only [sweepOlderPrefix,List.nil_append,List.length_nil,Nat.pow_zero,Nat.mul_one,clockSweep]
  | cons a A ih =>
    have E : clockSweep j ((a::A)++b::c::R)=(a-j)::clockSweep (4*j) (A++b::c::R) := by
      cases A <;> rfl
    rw [E,ih]
    simp only [sweepOlderPrefix,List.length_cons,Nat.pow_succ,List.cons_append]
    rw [show j*(4^A.length*4)=(4*j)*4^A.length by ac_rfl]

section
set_option exponentiation.threshold 4096 in
/-- The right width retained by the mixed band is already determined
by the second-cut ancestry. It becomes the first left pre-donor
word after the verified reversal decreases it by two. -/
theorem h452NormalizeMixedControlAfterSweep (A : List Nat) (q : Nat) (L : A.length=351) :
    ∃ T, clockSweep 1220008536 (A++[1220008542*4^352-1,q]) =
      T++[228751602*4^353-1,q+1220008536*4^352] := by
  refine ⟨sweepOlderPrefix 1220008536 A,?_⟩
  rw [postPeelClockSweepMiddle,L]
  simp only [clockSweep,List.cons.injEq,List.nil_append]
#print axioms h452NormalizeMixedControlAfterSweep
end
section
set_option exponentiation.threshold 4096 in
/-- Adding new leading words does not affect the control coordinate
extracted second in the reversal. A restored pre-donor whose
W-width is expressed as two times that coordinate plus one
therefore has the specific constant stored width. -/
theorem h452NormalizeMixedExtractControl (A J L U : List Nat)
    (tail p q z : Nat) (N : A.length=351)
    (E : (J++(clockSweep 1220008536 (A++[1220008542*4^352-1,tail])).map
        (fun v => (v-3)/2)).reverse++L=p::q::z::U) :
    2*q+1=228751602*4^353-3 := by
  obtain ⟨S,HS⟩ := h452NormalizeMixedControlAfterSweep A tail N
  rw [HS] at E
  simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append] at E
  have E' := (List.cons.inj E).2
  have Q : (228751602*4^353-1-3)/2=q := (List.cons.inj E').1
  rw [←Q]
#print axioms h452NormalizeMixedExtractControl
end
section
set_option exponentiation.threshold 4096 in
/-- Preserve the exact oldest surviving rail through the mixed
rotation, identifying the first pre-donor left width. -/
theorem bH452PostBandMixedReturnControl {n : Nat}
    (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3 h p q z last : Nat)
    (W R U A : List Nat)
    (P : ∀ a ∈ [l35,l31,l29,l27,l23,l21,l19,l15,l13,l11,l7,l3,r3], 1≤a)
    (PA : 1≤l41) (PB : 1≤l37)
    (PR : ∀ b ∈ clockSweep 1220008536 R, b%2=1 ∧ 3≤b)
    (AL : A.length=351) (RA : R=A++[1220008542*4^352-1,last])
    (E : (h452MixedRightCoordinates l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 r3 R).reverse++
      [l37-1,l41-1]++h::W=p::q::z::U)
    (H : MacroAt n (h452PostBandMixedResult l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3
      ((.Z,0)::(.W,2*h+2)::h452PostBandPullSlots W [(.Z,0),(.W,0),(.Z,0),(.O,0)]) R)) :
    MacroAt (n+18*(W.length+1)+229+7*(R.length+13))
      ⟨.mEL,(.O,1)::(.W,228751602*4^353-3)::(.O,0)::(.W,2*z+2)::(.Z,1)::
        h452PostBandTurnStack U [(.W,1),(.O,1)],
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩ := by
  let J := [l35-1,l31-1,l29-1,l27-1,l23-1,l21-1,l19-1,l15-1,l13-1,l11-1,l7-1,l3-1,r3-1]
  have EA : (J++(clockSweep 1220008536 (A++[1220008542*4^352-1,last])).map
      (fun v => (v-3)/2)).reverse++([l37-1,l41-1]++h::W)=p::q::z::U := by
    simpa only [J,h452MixedRightCoordinates,RA,List.append_assoc] using E
  have C := h452NormalizeMixedExtractControl A J ([l37-1,l41-1]++h::W) U last p q z AL EA
  have V := bH452PostBandMixedReturnExact l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 r3 h p q z
    W R U P PA PB PR E H
  rwa [C] at V
#print axioms bH452PostBandMixedReturnControl
end

end BB6.H452
