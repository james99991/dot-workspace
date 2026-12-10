import H452CanonSuffixControlsHead
namespace BB6.H452
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def recent : List Nat :=
    [3530964388,82996894623,8410612809,4685416702,209433818,3574662,0]
def fifthMeasuredSuffix : List Nat :=
    [8599860148510,1668930606238,296975473534,44181003574]++recent
def fifthMeasuredRightHead : List Nat :=
    [16821225615,165993789231,7061928713,88362006893,593950946045,3337861208381,17199720280637]
private def zeroX : H452Normalize33Tape := ⟨0,0,0,0,0,[]⟩

private theorem canonWritesLen (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length = W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

private theorem canonAgeLen (k : Nat) (W : List Nat) :
    (h452Normalize33Age k W).length = W.length := by
  induction W generalizing k with
  | nil => rfl
  | cons h W ih => simp only [h452Normalize33Age,List.length_cons,ih]

/-- The measured last eleven input widths pin the shallow exit even
if the earlier input lengths and all other widths are free. -/
theorem h452CanonMeasuredExit (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[]) (P : h452Normalize33LeftPaid X.a X.b X.c X.d (W++fifthMeasuredSuffix)) :
    let Y := h452Normalize33Result X (W++fifthMeasuredSuffix)
    h452Normalize33Frame Y [] [(.O,1)] =
      ⟨.mBR,[(.O,2),(.W,9370833404),(.Z,0),(.W,418867637),(.O,0),
         (.W,7149324),(.Z,1),(.W,1),(.O,1)],
         oddRelayFeed (fifthMeasuredRightHead++Y.R.drop 6)⟩ := by
  intro Y
  have LR := h452CanonFinalLeftSame X zeroX W [] recent 8599860148510 1668930606238 296975473534 44181003574
  simp only [List.append_assoc,List.nil_append] at LR
  have LL : Y.a=4685416700 ∧ Y.b=209433817 ∧ Y.c=3574661 ∧ Y.d=0 := by
    change Y.a=(h452Normalize33Result zeroX fifthMeasuredSuffix).a ∧
      Y.b=(h452Normalize33Result zeroX fifthMeasuredSuffix).b ∧
      Y.c=(h452Normalize33Result zeroX fifthMeasuredSuffix).c ∧
      Y.d=(h452Normalize33Result zeroX fifthMeasuredSuffix).d at LR
    exact LR
  have RO := h452Normalize33Vector X (W++fifthMeasuredSuffix) N P
  dsimp only at RO
  change (2*Y.p+13)::Y.R = _ at RO
  have RY := h452CanonFinalRightHeadSame X zeroX W [] recent 8599860148510 1668930606238 296975473534 44181003574
  dsimp only at RY
  let L := (h452Normalize33Age 0 (h452Normalize33Writes X.a X.b X.c X.d (W++fifthMeasuredSuffix)).reverse)
  have LH : L.take 7=fifthMeasuredRightHead := by
    have H : (h452Normalize33Age 0
      (h452Normalize33Writes zeroX.a zeroX.b zeroX.c zeroX.d fifthMeasuredSuffix).reverse).take 7 =
        fifthMeasuredRightHead := by decide +kernel
    change (h452Normalize33Age 0 (h452Normalize33Writes X.a X.b X.c X.d (W++fifthMeasuredSuffix)).reverse).take 7 =
      fifthMeasuredRightHead
    have C : L.take 7 =
        (h452Normalize33Age 0 (h452Normalize33Writes zeroX.a zeroX.b zeroX.c zeroX.d fifthMeasuredSuffix).reverse).take 7 := by
      simpa only [L,fifthMeasuredSuffix,List.append_assoc,List.nil_append,recent,List.length_cons,List.length_nil,Nat.reduceAdd] using RY
    exact C.trans H
  have L7 : 7≤L.length := by simp [L,canonAgeLen,canonWritesLen,fifthMeasuredSuffix,recent]
  have RV : (((2*Y.p+13)::Y.R).take 7)=fifthMeasuredRightHead := by
    rw [RO]
    change (L++_).take 7=_
    rw [List.take_append_of_le_length L7,LH]
  have RE : ((2*Y.p+13)::Y.R)=fifthMeasuredRightHead++Y.R.drop 6 := by
    have J := List.take_append_drop 7 ((2*Y.p+13)::Y.R)
    rw [RV] at J
    exact J.symm
  unfold h452Normalize33Frame
  rw [LL.1,LL.2.1,LL.2.2.1,LL.2.2.2,RE]
  rfl

theorem h452CanonicalBudgetDrop (fee : Nat) (R : List Nat)
    (B : ClockBudget fee R) (k : Nat) (I : k<R.length) :
    ClockBudget (fee*4^k) (R.drop k) := by
  induction k generalizing R fee with
  | zero => simpa using B
  | succ k ih =>
    cases R with
    | nil => simp at I
    | cons h R =>
      cases R with
      | nil => simp at I
      | cons g R =>
        have H := (show h%2=1 ∧ fee+1≤h ∧ ClockBudget (4*fee) (g::R) from B).2.2
        have J := ih (4*fee) (g::R) H (by simp only [List.length_cons] at *; omega)
        have K : (4*fee)*4^k=fee*4^(k+1) := by rw [Nat.pow_succ]; ac_rfl
        rw [K] at J
        exact J

theorem h452CanonMeasuredTailPaid251 (R : List Nat) (B : ClockBudget 1004 R)
    (N : 6<R.length) : ClockBudget 3604480 (R.drop 6) := by
  have J := h452CanonicalBudgetDrop 1004 R B 6 N
  exact clockBudgetMono (by decide : 3604480≤1004*4^6) _ J

#print axioms h452CanonMeasuredExit
#print axioms h452CanonMeasuredTailPaid251
end BB6.H452
