import H452NextUpperPhysical
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Process the recovered 345-row left packet. The right tape remains
explicit to permit a later guard proof; this theorem does not pay that
next packet sweep. -/
theorem bH452AfterElevenFromUpper {Pay : List Nat → Prop} {Carry : (List (TokL × Nat)) → Nat → Prop} (n j x : Nat) (At : H452ElevenGoal n j x Pay Carry) :
    let Q : Nat := 4^(j+360)
    let N := 1024*Q
    let J := h452FirstALongJ
    let C := 224*N-1577056
    let D := 448*Q+2*x-14522+1
    let E := 1024*N-h452UpperEDebt
    let z := (61*N-383604-J)/3
    let K := D-5-2*(N-8700)-2*z
    let M := E-4*C-16*J-168
    ∃ (t h i F : Nat) (W : List Nat) (U : List (TokL × Nat)), n≤t ∧ W.length=345 ∧
      Pay (((i::W.dropLast.dropLast).reverse.map (fun v => 2*v+3))++[2*h+5]) ∧
      6≤K ∧ 42≤M ∧ 2≤F ∧
      3*K+521*N/4=3*(1216*Q+2*x-1)+2*J+775833 ∧
      (K%2=0 ∧ M%2=0 ∧ F%2=0 ∧ 102*N-168≤M) ∧
      let (a,c,R) := h452NormalizeElevenWrite i (h+2) W
        [(.O,1),(.W,K-5),(.O,1),(.W,M-41),(.O,1),(.W,F+16*C+64*J+831)]
      H452GapLeftShape ((.O,0)::(.W,2*a+2)::U) ∧
      H452GapRightHead (2*c+2) ∧
      Carry ((.O,0)::(.W,2*a+2)::U) (2*c+2) ∧
      MacroAt (t+(64512*N-576*J-454189980)+3795)
        ⟨.mBR,(.O,0)::(.W,2*a+2)::U,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*c+2)::R⟩ := by
  intro Q N J C D E z K M
  obtain ⟨t,h,w,F,T,Time,K0,M0,F0,Kbal,Shape,Credits,H⟩ := At
  obtain ⟨i,v,W0,U,WI,L,Eq,Left,Wire,Right,Payload⟩ := Shape
  let W := W0++[v]
  let R : List (TokR × Nat) :=
    [(.O,1),(.W,K-5),(.O,1),(.W,M-41),(.O,1),(.W,F+16*C+64*J+831)]
  have In : MacroAt (t+(64512*N-576*J-454189980))
      ⟨.mBR,(.O,0)::(.W,2*i+2)::h452NormalizeElevenLeft W U,
        (.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*(h+2)+2)::R⟩ := by
    rw [←WI,←Eq,show 2*(h+2)+2=2*h+6 by omega]
    exact H
  have D0 : W.dropLast=W0 := by simp [W]
  refine ⟨t,h,i,F,W,U,Time,L,?_,K0,M0,F0,Kbal,Credits,?_,?_,?_,?_⟩
  · simpa only [D0] using Wire
  · rwa [h452ElevenWriteLast]
  · exact Right (h+2) R
  · rw [h452ElevenWriteLast]
    exact Payload (h+2) R
  ·
    have P := bH452NormalizeElevenSweep i (h+2) W U R In
    have LW : W.length=345 := L
    simpa only [LW,Nat.reduceMul,R] using P

#print axioms bH452AfterElevenFromUpper
end BB6.H452
