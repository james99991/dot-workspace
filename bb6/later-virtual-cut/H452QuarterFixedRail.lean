import H452QuarterHighVector
import H452QuarterPullback
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

theorem h452QuarterFixedRailDebit
    (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 w39 w35 w31 w29 w27 w25 w21 w19 w17 w15 w11 w9 w5 : Nat)
    (E1 : 2*b13+3=2*w5+17539021)
    (E2 : 2*b12+3=2*w9+4384755)
    (E3 : 2*b11+2=2*w11+1096190)
    (E4 : 2*b10+3=2*w15+274047)
    (E5 : 2*b9+5=2*w17+68513)
    (E6 : 2*b8+5=2*w19+17129)
    (E7 : 2*b7+3=2*w21+4283)
    (E8 : 2*b6+2=2*w25+1070)
    (E9 : 2*b5+5=2*w27+269)
    (E10 : 2*b4+4=2*w29+68)
    (E11 : 2*b3+2=2*w31+18)
    (E12 : 2*b2+0=2*w35+4)
    (E13 : 2*b1+3=2*w39+3) :
    let U : List Nat := [2*b1+5,2*b2+5,2*b3+17,2*b4+65,2*b5+249,2*b6+981,2*b7+3913,2*b8+15645,2*b9+62565,2*b10+250245,2*b11+1000965,2*b12+4003857,2*b13+16015413]
    let V : List Nat := [2*w39+3,2*w35+1,2*w31+1,2*w29+1,2*w27+1,2*w25+1,2*w21+1,2*w19+1,2*w17+1,2*w15+1,2*w11+1,2*w9+1,2*w5+1]
    ∀ i : Nat, i<13 → U[i]?.getD 0-2*4^i≤V[i]?.getD 0 := by
  intro U V i I
  have K : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases K with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [U,V,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
      Nat.reducePow,Nat.reduceMul]
    omega

#print axioms h452QuarterFixedRailDebit
end BB6.H452
