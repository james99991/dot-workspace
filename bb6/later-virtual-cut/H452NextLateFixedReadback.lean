import H452NextLatePeelSource
import ThinFixedWideMargins
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192

/-- Numerical controls are chronological and stop at the end of the
consumed digit window; the older unconsumed source is not discarded
from the actual machine, merely omitted from this readout. -/
def h452PeelRegisters : List Nat → List Nat → List Nat
  | k::ks, v::V => (v-5)/2 :: h452PeelRegisters ks (sweepOlderPrefix (4*k) V)
  | _, _ => []

def h452PeelRegisterResult : Nat → List (TokL × Nat) → List Nat → List Nat → Nat × List (TokL × Nat)
  | a,T,k::ks,b::B => h452PeelRegisterResult (2*b+3-k) (tallChildSuffix a T k) ks B
  | a,T,_,_ => (a,T)

theorem h452PeelRegistersFromInput {s a f : Nat} {A : List Nat} {T U : List (TokL × Nat)}
    {ds : List Nat} (H : H452LeftLedgerInput s a A T ds f U) :
    (h452PeelRegisters ds A).length=ds.length ∧
    h452PeelRegisterResult a T ds (h452PeelRegisters ds A)=(f,U) := by
  induction H with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s a k A T ds f U b H ih =>
    have E : (2*b+5-5)/2=b := by omega
    simpa only [h452PeelRegisters,E,List.length_cons,h452PeelRegisterResult,Nat.add_right_cancel_iff] using ih

theorem h452PeelRegistersTake (A P Q : List Nat) (L : P.length≤A.length) :
    (h452PeelRegisters (P++Q) A).take P.length=h452PeelRegisters P A := by
  induction P generalizing A with
  | nil => rfl
  | cons k P ih =>
    cases A with
    | nil => simp at L
    | cons v A =>
      rw [List.cons_append,h452PeelRegisters,List.length_cons,List.take_succ_cons,h452PeelRegisters,
        ih _ (by simpa only [h452SweepOlderPrefixLength,List.length_cons,Nat.add_le_add_iff_right] using L)]

theorem h452PeelRegistersRead {s a f : Nat} {A : List Nat} {T U : List (TokL × Nat)}
    {P Q : List Nat} {k : Nat}
    (H : H452LeftLedgerInput s a A T (P++k::Q) f U)
    (S : 4≤s) (D : ∀ d∈P, d≤3) :
    2*(h452PeelRegisters (P++k::Q) A)[P.length]?.getD 0+5 =
      A[P.length]?.getD 0-(s*4^P.length-P.foldl (fun j k => 4*(j-k)) s) := by
  have I : P.length<A.length := (h452LatePeelIndexedSource P Q k H S D).choose
  induction P generalizing s a A T with
  | nil =>
    cases H with
    | @cons _ _ _ _ _ _ _ _ c H =>
      have E : (2*c+5-5)/2=c := by omega
      simp only [List.nil_append,h452PeelRegisters,E,List.length_nil,List.getElem?_cons_zero,
        Option.getD_some,Nat.pow_zero,Nat.mul_one,List.foldl_nil,Nat.sub_self,Nat.sub_zero]
  | cons d P ih =>
    have K : d≤3 := D d (by simp)
    rw [List.cons_append] at H
    cases H with
    | @cons _ _ _ A _ _ _ _ c H =>
      have J : P.length<A.length := by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using I
      have Js : P.length<(sweepOlderPrefix (4*d) A).length := by simpa [h452SweepOlderPrefixLength] using J
      have X := ih H (by omega) (by intro k M; exact D k (by simp [M])) Js
      simp only [List.cons_append,h452PeelRegisters,List.length_cons,List.getElem?_cons_succ,List.foldl_cons]
      rw [X,List.getElem?_eq_getElem Js,Option.getD_some,h452SweepOlderPrefixAt _ _ _ J,
        List.getElem?_eq_getElem J,Option.getD_some,Nat.sub_sub]
      have Bound : P.foldl (fun j k => 4*(j-k)) (4*(s-d))≤(4*(s-d))*4^P.length := by
        simpa only [List.take_length] using h452LoadedDigitBillTakeLe (4*(s-d)) P.length P
      have E : (4*d)*4^P.length+(4*(s-d))*4^P.length=s*4^(P.length+1) := by
        rw [←Nat.add_mul,show 4*d+4*(s-d)=4*s by omega,Nat.pow_succ]
        ac_rfl
      congr 1
      omega

theorem h452PeelRegistersReadAt {s a f : Nat} {A : List Nat} {T U : List (TokL × Nat)}
    {ds : List Nat} (H : H452LeftLedgerInput s a A T ds f U)
    (S : 4≤s) (D : ∀ d∈ds, d≤3) (i : Nat) (I : i<ds.length) :
    2*(h452PeelRegisters ds A)[i]?.getD 0+5 =
      A[i]?.getD 0-(s*4^i-(ds.take i).foldl (fun j k => 4*(j-k)) s) := by
  let P := ds.take i
  have L : P.length=i := by simp [P,List.length_take,Nat.min_eq_left (by omega : i≤ds.length)]
  have E : ds=P++ds[i]::ds.drop (i+1) := by
    calc
      ds = P++ds.drop i := (List.take_append_drop i ds).symm
      _ = _ := by rw [List.drop_eq_getElem_cons I]
  have F : H452LeftLedgerInput s a A T (P++ds[i]::ds.drop (i+1)) f U := Eq.mp (congrArg (fun ds => H452LeftLedgerInput s a A T ds f U) E) H
  have R := h452PeelRegistersRead F S (by intro d M; exact D d (List.mem_of_mem_take M))
  rw [←E,L] at R
  exact R


def h452LateFixedDigits : List Nat := [2,3,1,3,1,0,2,0,0,2,1,1,2,2]

def h452LateFixedSlope (i : Nat) : Nat :=
  (h452LateFixedDigits.take i).foldl (fun j k => 4*(j-k)) 4

private theorem fixedIndexCases (i : Nat) (I : i<14) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega

theorem h452LateFixedSlopeBound (i : Nat) (I : i<14) :
    h452LateFixedSlope i≤4*4^i := by
  have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


private theorem fixedTapeRead41
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l41+1=(2*b0+3-2)+0 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[41]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead37
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l37+6=(2*b1+3-3)+2 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[37]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead35
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l35+18=(2*b2+3-1)+0 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[35]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead31
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l31+74=(2*b3+3-3)+2 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[31]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead29
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l29+292=(2*b4+3-1)+2 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[29]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead27
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l27+1163=(2*b5+3-0)+0 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[27]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead23
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l23+4655=(2*b6+3-2)+2 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[23]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead21
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l21+18617=(2*b7+3-0)+2 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[21]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead19
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l19+74463=(2*b8+3-0)+0 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[19]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead15
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l15+297855=(2*b9+3-2)+2 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[15]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead13
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l13+1191416=(2*b10+3-1)+2 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[13]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead11
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l11+4765658=(2*b11+3-1)+0 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[11]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead7
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l7+19062633=(2*b12+3-2)+0 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[7]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  simpa only [Nat.add_zero] using E.symm

private theorem fixedTapeRead3
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat)
    (Fin : h452PeelRegisterResult a T h452LateFixedDigits [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13]=(f,U)) :
    2*l3+76250533=(2*b13+3-2)+0 := by
  have E := congrArg (fun L : List (TokL × Nat) => (L[3]?.map Prod.snd).getD 0) Shape
  have F0 := congrArg Prod.fst Fin
  have F1 := congrArg Prod.snd Fin
  simp only [h452PeelRegisterResult,h452LateFixedDigits] at F0 F1
  rw [←F0,←F1] at E
  simp only [postPeelO2Left,List.foldr_nil,h452PostBandMixedLeft,tallChildSuffix,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some,Option.getD_some] at E
  omega

theorem h452LateFixedControlReadback
    (j : Nat) (A X : List Nat)
    (a f : Nat) (T U : List (TokL × Nat)) (l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 : Nat)
    (Shape : postPeelO2Left ((f-3)/2) [] U =
      h452PostBandMixedLeft l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 ((.Z,0)::(.W,a)::T))
    (LX : X.length=14) (Fin : h452PeelRegisterResult a T h452LateFixedDigits X=(f,U))
    (Reads : ∀ i : Nat, i<14 → 2*X[i]?.getD 0+5 =
      A[j+i]?.getD 0-(4*4^(j+i)-h452LateFixedSlope i))
    (Wide : ∀ i : Nat, i<14 → 4*4^(j+i)+8589934595≤A[j+i]?.getD 0) :
    ∀ i : Nat, i<14 → 2*[l41,l37,l35,l31,l29,l27,l23,l21,l19,l15,l13,l11,l7,l3][i]?.getD 0=A[j+i]?.getD 0-4*4^(j+i)-1 := by
  have Pack : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Nat, X=[b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13] := by
    cases X with
    | nil => simp at LX
    | cons b0 Z1 =>
      cases Z1 with
      | nil => simp at LX
      | cons b1 Z2 =>
        cases Z2 with
        | nil => simp at LX
        | cons b2 Z3 =>
          cases Z3 with
          | nil => simp at LX
          | cons b3 Z4 =>
            cases Z4 with
            | nil => simp at LX
            | cons b4 Z5 =>
              cases Z5 with
              | nil => simp at LX
              | cons b5 Z6 =>
                cases Z6 with
                | nil => simp at LX
                | cons b6 Z7 =>
                  cases Z7 with
                  | nil => simp at LX
                  | cons b7 Z8 =>
                    cases Z8 with
                    | nil => simp at LX
                    | cons b8 Z9 =>
                      cases Z9 with
                      | nil => simp at LX
                      | cons b9 Z10 =>
                        cases Z10 with
                        | nil => simp at LX
                        | cons b10 Z11 =>
                          cases Z11 with
                          | nil => simp at LX
                          | cons b11 Z12 =>
                            cases Z12 with
                            | nil => simp at LX
                            | cons b12 Z13 =>
                              cases Z13 with
                              | nil => simp at LX
                              | cons b13 Z14 =>
                                have Q : Z14=[] := by simpa using LX
                                subst Z14
                                exact ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,rfl⟩
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,Pack⟩ := Pack
  rw [Pack] at Fin Reads
  intro i I
  have Bound : h452LateFixedSlope i≤4*4^(j+i) :=
    Nat.le_trans (h452LateFixedSlopeBound i I)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by omega)))
  have P := Reads i I
  have W := Wide i I
  have Z := fixedIndexCases i I
  rcases Z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · as_aux_lemma =>
      have T := fixedTapeRead41 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 0=4 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead37 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 1=8 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead35 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 2=20 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead31 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 3=76 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead29 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 4=292 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead27 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 5=1164 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead23 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 6=4656 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead21 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 7=18616 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead19 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 8=74464 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead15 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 9=297856 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead13 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 10=1191416 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead11 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 11=4765660 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead7 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 12=19062636 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega
  · as_aux_lemma =>
      have T := fixedTapeRead3 a f T U l3 l7 l11 l13 l15 l19 l21 l23 l27 l29 l31 l35 l37 l41 Shape b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 Fin
      have S : h452LateFixedSlope 13=76250536 := by decide +kernel
      simp only [S,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at P W Bound ⊢
      omega

#print axioms h452PeelRegistersFromInput
#print axioms h452PeelRegistersReadAt
#print axioms h452LateFixedControlReadback
end BB6.H452
