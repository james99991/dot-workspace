import StripThroughThinBase
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Compose the 366-pair prefix with the next short core and its
literal 27-step exit. The strip's stronger deposit inequalities
derive that core's entire right clock budget. -/
theorem bH452PreDonorThrough366AndThin {n : Nat}
    (j b p c q r s u : Nat) (W V R : List Nat) (T : List (TokL × Nat)) (L : W.length=366)
    (Scale : 2*p+1=(48*4^(j+367)+1)+16*(4^(j+367)-76250534*4^353)+1220008544*4^352+6)
    (Pay : ∀ i (I : i<W.length), 2*4^(W.length-1-i)≤(h452StripControl0::b::W)[i]'(by simp only [List.length_cons]; omega)+2)
    (Left : let X := h452NormalizeStripResult h452StripControl0 b W [2*p+1,9]
      2≤X.1 ∧ 2≤X.2.1)
    (Right : (h452NormalizeStripResult h452StripControl0 b W [2*p+1,9]).2.2.1=
      (2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R)
    (NR : R≠[])
    (H : MacroAt n ⟨.mEL,(.O,1)::(.W,228751602*4^353-3)::(.O,0)::(.W,2*b+4)::
          (W++(c+1)::V).foldr (fun q U => (.Z,1)::(.W,2*q+5)::U) T,
        [(.W,1),(.O,1),(.W,2*p+1),(.O,1),(.W,9)]⟩) :
    let X := h452NormalizeStripResult h452StripControl0 b W [2*p+1,9]
    let a' := X.1-2
    let b' := X.2.1-2
    MacroAt (n+4+X.2.2.2+shortCount (R.length+3)+27)
      ⟨.mBR,(.O,2)::(.W,2*r+7)::(.O,1)::(.W,2*q+7)::(.O,1)::(.W,2*a'+8)::
          (.Z,0)::(.W,2*b'+9)::(.O,0)::(.W,2*c+6)::
          V.foldr (fun q U => (.Z,1)::(.W,2*q+5)::U) T,
        oddRelayFeed ((2*s+7)::(2*u+7)::clockSweep 512 R)⟩ := by
  let X := h452NormalizeStripResult h452StripControl0 b W [2*p+1,9]
  have Pay0 (i : Nat) (I : i<W.length) : 4^(W.length-1-i)≤
      (h452StripControl0::b::W)[i]'(by simp only [List.length_cons]; omega)+2 := by
    have H := Pay i I
    omega
  have K := bH452PreDonorThrough366 j b p W ((c+1)::V) T L Scale Pay0 H
  have B := h452PreDonorPays366PlusTwo j p Scale
  rw [←L] at B
  have B2 := h452StripOutputReserveOfPowers 2 h452StripControl0 b p W
    (by intro i I; have Y := Pay i I; omega) B
  change ClockBudget 2 X.2.2.1 at B2
  change X.2.2.1=(2*q+9)::(2*r+15)::(2*s+39)::(2*u+135)::R at Right
  rw [Right] at B2
  have C : MacroAt (n+4+X.2.2.2) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*X.1+3)::
       (.O,0)::(.W,2*X.2.1+4)::(.Z,1)::(.W,2*(c+1)+5)::
       V.foldr (fun q U => (.Z,1)::(.W,2*q+5)::U) T,oddRelayFeed X.2.2.1⟩ := by
    cases E : h452NormalizeStripResult h452StripControl0 b W [2*p+1,9] with
    | mk x P =>
      rcases P with ⟨y,Y,t⟩
      rw [E] at K
      simpa only [X,E,h452NormalizeStripLeft,List.foldr_cons,List.foldr_nil] using K
  have HA : 2*(X.1-2)+7=2*X.1+3 := by change 2≤X.1 ∧ _ at Left; omega
  have HB : 2*(X.2.1-2)+8=2*X.2.1+4 := by change _ ∧ 2≤X.2.1 at Left; omega
  have HC : 2*(c+1)+5=2*c+7 := by omega
  exact bH452NormalizeShortThroughThin27 (X.1-2) (X.2.1-2) q r s u c _ R NR B2
    (by simpa only [HA,HB,HC,Right] using C)

#print axioms bH452PreDonorThrough366AndThin
end BB6.H452
