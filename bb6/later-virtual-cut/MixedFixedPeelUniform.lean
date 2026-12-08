import MixedHighUniformBook
namespace BB6.H452
set_option maxHeartbeats 1500000
theorem h452FloorThirteenUniformRails (g e b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (H : h452UniformDeposit (g+2) e [2*b1+5,2*b2+5,2*b3+17,2*b4+65,2*b5+249,2*b6+981,2*b7+3913,2*b8+15645,2*b9+62565,2*b10+250245,2*b11+1000965,2*b12+4003857,2*b13+16015413]) :
    ∃ (w5 w9 w11 w15 w17 w19 w21 w25 w27 w29 w31 w35 w39 : Nat),
      2*b13+3=2*w5+17539021 ∧
      2*b12+3=2*w9+4384755 ∧
      2*b11+2=2*w11+1096190 ∧
      2*b10+3=2*w15+274047 ∧
      2*b9+5=2*w17+68513 ∧
      2*b8+5=2*w19+17129 ∧
      2*b7+3=2*w21+4283 ∧
      2*b6+2=2*w25+1070 ∧
      2*b5+5=2*w27+269 ∧
      2*b4+4=2*w29+68 ∧
      2*b3+2=2*w31+18 ∧
      2*b2+0=2*w35+4 ∧
      2*b1+3=2*w39+3 ∧
      h452UniformDeposit g e [2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1] := by
  simp only [h452UniformDeposit,and_true] at H ⊢
  obtain ⟨O1,C1,O2,C2,O3,C3,O4,C4,O5,C5,O6,C6,O7,C7,O8,C8,O9,C9,O10,C10,O11,C11,O12,C12,O13,C13⟩ := H
  refine ⟨(b13-8769509),(b12-2192376),(b11-548094),(b10-137022),(b9-34254),(b8-8562),(b7-2140),(b6-534),(b5-132),(b4-32),(b3-8),(b2-2),(b1-0),?_⟩
  repeat' apply And.intro <;> omega

theorem h452FloorSharpUniformRails (w p q g e : Nat) (R U : List Nat) (N : U≠[])
    (E : clockSweep (4*(w-1)) R=p::q::U)
    (B : ClockBudget (4*(w-1)+(70156090+g*4^13)+e) R) :
    ∃ x y, p=2*x+70156091 ∧ q=2*y+280624361 ∧
      h452UniformDeposit (g*4^13) e [2*x+1,2*y+1] ∧
      ClockBudget (1122497440+g*4^15) U := by
  let k := 70156090+g*4^13+e
  have P := clockBudgetSweep (4*(w-1)) k R (by omega) (by
    have E : 4*(w-1)+k=4*(w-1)+(70156090+g*4^13)+e := by dsimp [k]; omega
    rwa [E])
  rw [E] at P
  cases U with
  | nil => exact (N rfl).elim
  | cons u S =>
    change p%2=1 ∧ k+1≤p ∧ q%2=1 ∧ 4*k+1≤q ∧
      ClockBudget (4*(4*k)) (u::S) at P
    obtain ⟨O1,B1,O2,B2,B3⟩ := P
    dsimp only [k] at B1 B2 B3
    refine ⟨(p-70156091)/2,(q-280624361)/2,by omega,by omega,?_,?_⟩
    · simp only [h452UniformDeposit,and_true]
      repeat' apply And.intro <;> omega
    · rw [show 1122497440+g*4^15=4*(4*(70156090+g*4^13)) by omega]
      exact clockBudgetMono (by omega) _ B3


#print axioms h452FloorThirteenUniformRails
#print axioms h452FloorSharpUniformRails
end BB6.H452
