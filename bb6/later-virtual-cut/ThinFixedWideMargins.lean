import MixedLeftUniform
namespace BB6.H452
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem dTwoPostPeelFixedWideMargins {a f e : Nat} {T U : List (TokL × Nat)}
    (HE : 8589934594≤e) (H : H452LeftLedgerUniform e 4 a T [2,3,1,3,1,0,2,0,0,2,1,1,2,2] f U) :
    ∃ (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat),
      (∀ m ∈ [l3,l7,l11,l13,l15,l19,l21,l23,l27,l29,l31,l35,l37,l41], 4294967297≤m) ∧
      postPeelO2Left ((f-3)/2) [] U = h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T) := by
  cases H with
  | cons b0 B0 A0 =>
    cases A0 with
    | cons b1 B1 A1 =>
      cases A1 with
      | cons b2 B2 A2 =>
        cases A2 with
        | cons b3 B3 A3 =>
          cases A3 with
          | cons b4 B4 A4 =>
            cases A4 with
            | cons b5 B5 A5 =>
              cases A5 with
              | cons b6 B6 A6 =>
                cases A6 with
                | cons b7 B7 A7 =>
                  cases A7 with
                  | cons b8 B8 A8 =>
                    cases A8 with
                    | cons b9 B9 A9 =>
                      cases A9 with
                      | cons b10 B10 A10 =>
                        cases A10 with
                        | cons b11 B11 A11 =>
                          cases A11 with
                          | cons b12 B12 A12 =>
                            cases A12 with
                            | cons b13 B13 A13 =>
                              cases A13
                              simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at B0 B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13
                              have E3 : 2*(((2*b13+3-2)-76250533)/2)+76250533=((2*b13+3-2)) := by omega
                              have E7 : 2*(((2*b12+3-2)-19062633)/2)+19062633=((2*b12+3-2)) := by omega
                              have E11 : 2*(((2*b11+3-1)-4765658)/2)+4765658=((2*b11+3-1)) := by omega
                              have E13 : 2*(((2*b10+3-1)+2-1191416)/2)+1191416=((2*b10+3-1)+2) := by omega
                              have E15 : 2*(((2*b9+3-2)+2-297855)/2)+297855=((2*b9+3-2)+2) := by omega
                              have E19 : 2*(((2*b8+3-0)-74463)/2)+74463=((2*b8+3-0)) := by omega
                              have E21 : 2*(((2*b7+3-0)+2-18617)/2)+18617=((2*b7+3-0)+2) := by omega
                              have E23 : 2*(((2*b6+3-2)+2-4655)/2)+4655=((2*b6+3-2)+2) := by omega
                              have E27 : 2*(((2*b5+3-0)-1163)/2)+1163=((2*b5+3-0)) := by omega
                              have E29 : 2*(((2*b4+3-1)+2-292)/2)+292=((2*b4+3-1)+2) := by omega
                              have E31 : 2*(((2*b3+3-3)+2-74)/2)+74=((2*b3+3-3)+2) := by omega
                              have E35 : 2*(((2*b2+3-1)-18)/2)+18=((2*b2+3-1)) := by omega
                              have E37 : 2*(((2*b1+3-3)+2-6)/2)+6=((2*b1+3-3)+2) := by omega
                              have E41 : 2*(((2*b0+3-2)-1)/2)+1=((2*b0+3-2)) := by omega
                              have W : 2*((2*b13+3-2-3)/2)+3=2*b13+3-2 := by omega
                              refine ⟨(((2*b13+3-2)-76250533)/2),(((2*b12+3-2)-19062633)/2),(((2*b11+3-1)-4765658)/2),(((2*b10+3-1)+2-1191416)/2),(((2*b9+3-2)+2-297855)/2),(((2*b8+3-0)-74463)/2),(((2*b7+3-0)+2-18617)/2),(((2*b6+3-2)+2-4655)/2),(((2*b5+3-0)-1163)/2),(((2*b4+3-1)+2-292)/2),(((2*b3+3-3)+2-74)/2),(((2*b2+3-1)-18)/2),(((2*b1+3-3)+2-6)/2),(((2*b0+3-2)-1)/2),?_⟩
                              constructor
                              · intro m M
                                simp only [List.mem_cons,List.mem_nil_iff,or_false] at M
                                rcases M with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
                              · simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,W,E3,E7,E11,E13,E15,E19,E21,E23,E27,E29,E31,E35,E37,E41]


#print axioms dTwoPostPeelFixedWideMargins
end BB6.H452
