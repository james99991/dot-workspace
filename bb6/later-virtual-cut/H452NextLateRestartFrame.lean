import H452NextLateFirstVector
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

/-- Turn the first five stored half-widths of the exact reversal into
the next Tall/Short frame, without throwing away its trailing tape. -/
theorem bH452LateReversalThroughRestartFrame {n : Nat}
    (a b c d e z : Nat) (S : List Nat) (A : 7≤a) (B : 1≤b)
    (H : MacroAt n
      ⟨.mAR,(.O,0)::(.Z,0)::NormalizeTurn.h452PostBandTurnStack (a::b::c::d::e::S)
        [(.W,2*z+1),(.Z,1),(.W,1),(.O,1)],[]⟩) :
    MacroAt (n+331)
      (h452Normalize33Frame ⟨b-1,c,d,e+1,a-7,[17]⟩
        ((S.map (fun v => v+1))++[z,0]) [(.O,1)]) := by
  let T := (.Z,1)::NormalizeTurn.h452PostBandTurnStack (e::S)
    [(.W,2*z+1),(.Z,1),(.W,1),(.O,1)]
  have C0 : 2*(a-1)+5=2*a+3 := by omega
  have C1 : 2*(c+1)+1=2*c+3 := by omega
  have C2 : 2*(d+1)+1=2*d+3 := by omega
  have S0 : MacroAt n
      ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*(a-1)+5)::(.Z,1)::(.W,2*b+3)::
        (.Z,1)::(.W,2*(c+1)+1)::(.Z,1)::(.W,2*(d+1)+1)::T,[]⟩ := by
    simpa only [C0,C1,C2,T,NormalizeTurn.h452PostBandTurnStack,List.foldr_cons] using H
  have J := bH452NormalizeEmptyThroughRestart (a-1) b (c+1) (d+1) T S0
  have F (S : List Nat) :
      (S.map (fun v => v+1)++[z,0]).foldr (fun d L => (.Z,1)::(.W,2*d+1)::L)
        ([(.O,1)] : List (TokL × Nat)) =
      (.Z,1)::NormalizeTurn.h452PostBandTurnStack S [(.W,2*z+1),(.Z,1),(.W,1),(.O,1)] := by
    induction S with
    | nil => rfl
    | cons h S ih =>
      simp only [List.map_cons,List.cons_append,List.foldr_cons,ih,
        NormalizeTurn.h452PostBandTurnStack,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
  have E0 : 2*(b-1)+4=2*b+2 := by omega
  have E1 : 2*c+3=2*(c+1)+1 := by omega
  have E2 : 2*d+2=2*(d+1) := by omega
  have E3 : 2*(e+1)+1=2*e+3 := by omega
  have E4 : 2*(a-7)+13=2*(a-1)+1 := by omega
  simpa only [h452Normalize33Frame,E0,E1,E2,E3,E4,F,T,
    NormalizeTurn.h452PostBandTurnStack,List.foldr_cons] using J

theorem h452LateRestartRightMinimal (a k : Nat) (_A : 7≤a)
    (F : 258*4^k-4≤2*(a-7)+12) :
    ClockBudget (258*4^k-4) [2*(a-7)+13,17] := by
  change (2*(a-7)+13)%2=1 ∧ (258*4^k-4)+1≤2*(a-7)+13 ∧ 17%2=1
  omega

#print axioms bH452LateReversalThroughRestartFrame
#print axioms h452LateRestartRightMinimal
end BB6.H452
