import ThinStartupHealthDef
import ThinNextTall
namespace BB6.H452
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
theorem postPeelClockSweepMiddle (j b c : Nat) (A R : List Nat) :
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
set_option linter.unusedSimpArgs false
theorem h452NormalizeHealthToBudget (k q : Nat) (R : List Nat) (LE : q≤k)
    (H : h452NormalizeTallHealth k R) : ClockBudget q R := by
  induction R generalizing k q with
  | nil => exact H
  | cons w R ih =>
    cases R with
    | nil => exact H
    | cons x R =>
      obtain ⟨O,Y,T⟩ := H
      exact ⟨O,by omega,ih (4*k) (4*q) (by omega) T⟩

theorem h452NormalizeHealthSpend (a b : Nat) (R : List Nat) (EA : a%2=0)
    (H : h452NormalizeTallHealth (a+b) R) :
    h452NormalizeTallHealth b (clockSweep a R) := by
  induction R generalizing a b with
  | nil => exact H
  | cons w R ih =>
    cases R with
    | nil =>
      change (w+a)%2=1
      change w%2=1 at H
      omega
    | cons x R =>
      obtain ⟨O,W,T⟩ := H
      have K := ih (4*a) (4*b) (by omega) (by simpa only [Nat.mul_add] using T)
      change h452NormalizeTallHealth b ((w-a)::clockSweep (4*a) (x::R))
      cases Z : clockSweep (4*a) (x::R) with
      | nil =>
        have L := clockSweep_length (4*a) (x::R)
        rw [Z] at L
        simp at L
      | cons y S =>
        rw [Z] at K
        exact ⟨by omega,by omega,K⟩

theorem h452NormalizeMarkTwo (j : Nat) : 16≤(4:Nat)^(j+2) := by
  exact Nat.le_trans (by decide : 16≤4^2)
    (Nat.pow_le_pow_right (by decide : 0<4) (by omega))

/-- The first normalization descent stops using the ordinary
three-tall cell once its single deficient marked width is the
second right rail. All earlier cells pay from the stronger
virtual vector; only the real marked width's local bound is used. -/
theorem h452NormalizeTallRunToMarked (j a : Nat) (A R : List Nat)
    (L : A.length=j+1) (N : R≠[]) (HA : 1≤a)
    (G : h452NormalizeTallHealth 16 (A++(16*4^A.length+9)::R)) :
    h452NormalizeTallRunBudget j a (A++(16*4^A.length-25)::R) := by
  induction j generalizing a A R with
  | zero => trivial
  | succ j ih =>
    cases A with
    | nil => simp at L
    | cons p A =>
      cases A with
      | nil => simp at L
      | cons q A =>
        cases R with
        | nil => exact (N rfl).elim
        | cons r R =>
          let P := q::A
          let m := 4^P.length
          let v := 16*4^((p::P).length)+9
          let w := 16*4^((p::P).length)-25
          let R0 := r::R
          let S := sweepOlderPrefix 48 P
          let V := clockSweep (4*(48*m)) R0
          have L0 : (p::P).length=j+2 := L
          have L1 : P.length=j+1 := by simp only [List.length_cons] at L0; omega
          have MB : 16≤4^((p::P).length) := by rw [L0]; exact h452NormalizeMarkTwo j
          have M : 4≤m := by
            dsimp only [m]
            rw [L1,Nat.pow_succ]
            have H := Nat.pow_pos (by decide : 0<4) (n:=j)
            omega
          have G0 : h452NormalizeTallHealth 16 (p::q::(A++v::R0)) := G
          obtain ⟨O0,B0,G1⟩ := G0
          have G2 : h452NormalizeTallHealth 64 (q::(A++v::R0)) := G1
          have O1 : q%2=1 := by cases A <;> exact G2.1
          have B1 : 64+9≤q := by cases A <;> exact G2.2.1
          have B : ClockBudget 12 ((p::P)++v::R0) :=
            h452NormalizeHealthToBudget 16 12 _ (by decide) G
          have W0 : w%2=1 := by dsimp [w]; omega
          have W1 : 12*4^((p::P).length)+1≤w := by dsimp [w]; omega
          have BR := clockBudgetReplaceMiddle 12 v w (p::P) R0 N B W0 W1
          have EX : 4^((p::P).length)=4*m := by simp [m,Nat.pow_succ,Nat.mul_comm]
          have V0 : v-48*m=16*m+9 := by dsimp only [v]; rw [EX]; omega
          have W2 : w-48*m=16*m-25 := by dsimp only [w]; rw [EX]; omega
          have G3 := h452NormalizeHealthSpend 48 16 (P++v::R0) (by decide) G1
          rw [postPeelClockSweepMiddle,V0] at G3
          have LS : S.length=j+1 := (h452SweepOlderPrefixLength 48 P).trans L1
          have Vn : V≠[] := by
            intro Z
            have LL := clockSweep_length (4*(48*m)) R0
            change (V.length=R0.length) at LL
            rw [Z] at LL
            simp [R0] at LL
          have SP : 4^S.length=m := by dsimp only [m]; rw [LS,L1]
          have G4 : h452NormalizeTallHealth 16 (S++(16*4^S.length+9)::V) := by
            rw [SP]
            exact G3
          have NA : 1≤(p-21)/2 := by omega
          have K := ih ((p-21)/2) S V LS Vn NA G4
          rw [SP] at K
          refine ⟨by simp,HA,by omega,by omega,O0,O1,BR,?_⟩
          change h452NormalizeTallRunBudget j ((p-21)/2) (clockSweep 48 (P++w::R0))
          rw [postPeelClockSweepMiddle,W2]
          exact K
#print axioms h452NormalizeTallRunToMarked
end
section
theorem bH452NormalizeMarkedGhost7 {n : Nat} (a b p : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*p+7)::(.O,1)::(.W,7)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+7)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,7)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.W,2*p+7)::(.O,1)::(.W,7)::R⟩ := .next H0 (by h452_normal_literal)
  have H2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.Z,0)::(.W,2*p+7)::(.O,1)::(.W,7)::R⟩ := .next H1 (by h452_normal_literal)
  have H3 : MacroAt (n+3) ⟨.mBR,(.O,3)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.Z,0)::(.W,2*p+7)::(.O,1)::(.W,7)::R⟩ := .next H2 (by h452_normal_literal)
  have H4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,2*p+7)::(.O,1)::(.W,7)::R⟩ := .next H3 (by h452_normal_literal)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*p+8)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,1)::(.W,7)::R⟩ := .next H4 (by h452_normal_literal)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*p+8)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.Z,0)::(.O,0)::(.W,7)::R⟩ := .next H5 (by h452_normal_literal)
  exact .next H6 (by h452_normal_literal)

#print axioms bH452NormalizeMarkedGhost7

theorem bH452NormalizeMarkedShort14 {n : Nat} (a b p q : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*p+6)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,4)::(.O,1)::(.W,2*q+7)::R⟩) :
    MacroAt (n+14) ⟨.mBR,(.O,2)::(.W,3)::(.O,1)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*q+7)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*p+6)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,2)::(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H0 (by h452_normal_literal)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*p+6)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,0)::(.O,1)::(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H1 (by h452_normal_literal)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,2*p+7)::(.O,1)::(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H2 (by h452_normal_literal)
  have H4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,2*p+7)::(.O,1)::(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H3 (by h452_normal_literal)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*p+7)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,1)::(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H4 (by h452_normal_literal)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*p+7)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.Z,0)::(.O,0)::(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H5 (by h452_normal_literal)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H6 (by h452_normal_literal)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H7 (by h452_normal_literal)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.Z,0)::(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H8 (by h452_normal_literal)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,0)::(.Z,0)::(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H9 (by h452_normal_literal)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H10 (by h452_normal_literal)
  have H12 : MacroAt (n+12) ⟨.mAR,(.O,0)::(.W,4)::(.O,1)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,1)::(.W,2*q+7)::R⟩ := .next H11 (by h452_normal_literal)
  have H13 : MacroAt (n+13) ⟨.mFL,(.O,0)::(.W,4)::(.O,1)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.Z,0)::(.O,0)::(.W,2*q+7)::R⟩ := .next H12 (by h452_normal_literal)
  exact .next H13 (by h452_normal_literal)

#print axioms bH452NormalizeMarkedShort14

theorem bH452NormalizeMarkedToFour6 {n : Nat} (a b p q : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2)::(.O,1)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,2*q+8)::R⟩) :
    MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.Z,0)::(.O,0)::(.W,2*q+7)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2)::(.O,1)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,2)::(.W,2*q+7)::R⟩ := .next H0 (by h452_normal_literal)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2)::(.O,1)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,0)::(.O,1)::(.W,2*q+7)::R⟩ := .next H1 (by h452_normal_literal)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H2 (by h452_normal_literal)
  have H4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.W,3)::(.O,1)::(.W,2*q+7)::R⟩ := .next H3 (by h452_normal_literal)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::T,(.O,1)::(.W,2*q+7)::R⟩ := .next H4 (by h452_normal_literal)
  exact .next H5 (by h452_normal_literal)

#print axioms bH452NormalizeMarkedToFour6

end
section
set_option linter.unusedSimpArgs false
/-- The rail of width 39 is too small for the ordinary third tall
turn, but the literal exit consumes the previous head. It then
pays on the surviving width 7 before consuming width 3 literally. -/
theorem bH452NormalizeMarkedExitToFour {n : Nat} (a b p r : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (NR : R≠[]) (B : ClockBudget 148 ((2*r+155)::R))
    (H : MacroAt n ⟨.mBR,h452NormalizeTallFrame a b T,
      oddRelayFeed ((2*p+23)::39::(2*r+155)::R)⟩) :
    MacroAt (n+2*coreCount (R.length+2)+coreCount (R.length+1)+coreCount R.length+59)
      ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+14)::(.Z,0)::(.W,2*a+7)::
        (.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T,
        (.Z,0)::(.O,0)::(.W,2*r+7)::corePack (clockSweep 592 R)⟩ := by
  let Q := (2*r+155)::R
  let U := (2*p+23)::39::Q
  let V := (2*p+19)::23::clockSweep 64 Q
  let X := (2*p+15)::7::clockSweep 128 Q
  let K := coreCount (R.length+2)
  let J := coreCount (R.length+1)
  have EN (k : Nat) : clockSweep k Q≠[] := by
    intro E
    have L := clockSweep_length k Q
    rw [E] at L
    simp [Q] at L
  have B8 : ClockBudget 8 U := by
    have G := clockBudgetMono (by decide : 128≤148) Q B
    exact ⟨by omega,by omega,by decide,by decide,G⟩
  have F1 : clockSweep 4 U=V := by
    dsimp [U,V]
    rw [h452NormalizeTallSweep2 _ _ _ (by simp [Q])]
    simp only [List.cons.injEq,and_true]
    omega
  have F2 : clockSweep 4 V=X := by
    dsimp [V,X]
    rw [h452NormalizeTallSweep2 _ _ _ (EN 64),clockSweep_add]
    simp only [List.cons.injEq,and_true,Nat.reduceAdd]
    omega
  have A1 := bBuriedFloorTallCore (2*a+7) (2*p+23) (39::Q)
    ((.O,1)::(.W,2*b+8)::(.Z,0)::(.W,0)::T)
    (clockBudgetMono (by decide : 4≤8) U B8) H
  change MacroAt (n+K) ⟨.mBR,(.O,1)::(.W,2*a+8)::(.O,1)::(.W,2*b+8)::
    (.Z,0)::(.W,0)::T,dTwoBuriedCoreOutput (clockSweep 4 U)⟩ at A1
  rw [F1] at A1
  have A2 := bH452NormalizeTallSeven a b (p+6) ((.Z,0)::(.W,0)::T)
    (corePack (23::clockSweep 64 Q)) (by
      simpa only [V,dTwoBuriedCoreOutput,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using A1)
  have Bv : ClockBudget 4 V := F1 ▸ clockBudgetSweep 4 4 U (by decide) B8
  have A3 := bBuriedFloorTallCore (2*a+6) (2*p+19) (23::clockSweep 64 Q)
    ((.Z,0)::(.W,2*b+8)::(.Z,0)::(.W,0)::T) Bv (by
      simpa only [oddRelayFeed,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using A2)
  rw [show (2*p+19)::23::clockSweep 64 Q=V from rfl,F2] at A3
  have A4 := bH452NormalizeTallTwentyFive a b (p+4) T
    (corePack (7::clockSweep 128 Q)) (by
      simpa only [X,dTwoBuriedCoreOutput,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using A3)
  have A5 := bH452NormalizeMarkedGhost7 a b (p+4) ((.Z,0)::(.W,0)::T)
    (corePack (clockSweep 128 Q)) (by
      simpa only [corePack,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using A4)
  have B128 : ClockBudget 20 (clockSweep 128 Q) :=
    clockBudgetSweep 128 20 Q (by decide) B
  have B16 : ClockBudget 16 (clockSweep 128 Q) :=
    clockBudgetMono (by decide : 16≤20) _ B128
  have B7 : ClockBudget 4 (7::clockSweep 128 Q) := by
    cases C : clockSweep 128 Q with
    | nil => exact (EN 128 C).elim
    | cons h U => exact ⟨by decide,by decide,C ▸ B16⟩
  have A6 := bBuriedFloorTallCore (2*(p+4)+5) 7 (clockSweep 128 Q)
    ((.O,1)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T) B7 A5
  have G144 : clockSweep 4 (7::clockSweep 128 Q)=3::clockSweep 144 Q := by
    cases Z : clockSweep 128 Q with
    | nil => exact (EN 128 Z).elim
    | cons h R =>
      have EZ : clockSweep 4 (7::h::R)=3::clockSweep 16 (h::R) := rfl
      rw [←Z] at EZ
      rw [clockSweep_add] at EZ
      simpa only [Z,Nat.reduceAdd] using EZ
  have J144 : clockSweep 144 Q=(2*r+11)::clockSweep 576 R := by
    cases R with
    | nil => exact (NR rfl).elim
    | cons h R =>
      simp only [Q,clockSweep,Nat.reduceMul,List.cons.injEq,and_true]
      omega
  rw [G144,J144] at A6
  have A7 := bH452NormalizeMarkedShort14 a b (p+4) (r+2) ((.Z,0)::(.W,0)::T)
    (corePack (clockSweep 576 R)) (by
      simpa only [dTwoBuriedCoreOutput,corePack,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using A6)
  have B144 : ClockBudget 4 (clockSweep 144 Q) :=
    clockBudgetSweep 144 4 Q (by decide) B
  have A8 := bBuriedFloorTallCore 1 (2*r+11) (clockSweep 576 R)
    ((.O,1)::(.W,2*(p+4)+6)::(.Z,0)::(.W,2*a+7)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*b+6)::(.Z,0)::(.W,0)::T)
    (J144 ▸ B144) (by
      simpa only [oddRelayFeed,Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using A7)
  have G148 : clockSweep 4 ((2*r+11)::clockSweep 576 R)=(2*r+7)::clockSweep 592 R := by
    rw [←J144,clockSweep_add]
    cases R with
    | nil => exact (NR rfl).elim
    | cons h R =>
      simp only [Q,clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true]
      omega
  rw [G148] at A8
  have A9 := bH452NormalizeMarkedToFour6 a b (p+4) r ((.Z,0)::(.W,0)::T)
    (corePack (clockSweep 592 R)) (by simpa only [dTwoBuriedCoreOutput,Nat.add_assoc,Nat.reduceAdd] using A8)
  simp only [Q,clockSweep_length,List.length_cons,Nat.mul_add,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] at A9
  have E : n+(K+(7+(coreCount (R.length+2)+(32+(coreCount (R.length+1)+(14+(coreCount R.length+6))))))) =
      n+2*coreCount (R.length+2)+coreCount (R.length+1)+coreCount R.length+59 := by
    dsimp only [K]
    omega
  simpa only [E] using A9
#print axioms bH452NormalizeMarkedExitToFour
end
section
theorem h452NormalizeClockSweepZero (R : List Nat) : clockSweep 0 R=R := by
  induction R with
  | nil => rfl
  | cons h R ih => cases R <;> simp [clockSweep,ih]
/-- Each cell debits the surviving suffix at four times the next
cell's local scale. Hence the exact cumulative charge is geometric. -/
theorem h452NormalizeTallRunVector (k a b : Nat) (R : List Nat) (T : List (TokL × Nat))
    (B : h452NormalizeTallRunBudget k a R) (L : k+2≤R.length) :
    let (_,_,V,_,_) := h452NormalizeTallRun k a b R T
    V=clockSweep (16*(4^k-1)) (R.drop k) := by
  induction k generalizing a b R T with
  | zero =>
    exact (h452NormalizeClockSweepZero R).symm
  | succ k ih =>
    cases R with
    | nil => exact B.elim
    | cons p R =>
      cases R with
      | nil => exact B.elim
      | cons q R =>
        obtain ⟨NR,HA,HP,HQ,P,Q,CB,B⟩ := B
        let V := clockSweep 48 (q::R)
        let U := h452NormalizeTallDeposit b T
        have LV : V.length=(q::R).length := clockSweep_length _ _
        have L1 : k+2≤(q::R).length := by simp only [List.length_cons] at L ⊢; omega
        have J := ih ((p-21)/2) (a-1) V U B (LV.symm ▸ L1)
        have ND : (q::R).drop k≠[] := by
          intro E
          have K : ((q::R).drop k).length=(q::R).length-k := List.length_drop
          rw [E,List.length_nil] at K
          omega
        have DV := dTwoFloorSweepDrop 48 k (q::R) ND
        cases E : h452NormalizeTallRun k ((p-21)/2) (a-1) V U with
        | mk x P =>
          rcases P with ⟨y,W,T,t⟩
          rw [E] at J
          change W=clockSweep (16*(4^k-1)) (V.drop k) at J
          dsimp only [V] at J
          rw [DV,clockSweep_add] at J
          have T0 : 1≤(4:Nat)^k := Nat.pow_pos (by decide)
          have C : 48*4^k+16*(4^k-1)=16*(4^(k+1)-1) := by rw [Nat.pow_succ]; omega
          rw [C] at J
          change (let (_,_,L,_,_) := h452NormalizeTallRun k ((p-21)/2) (a-1) V U;
            L=clockSweep (16*(4^(k+1)-1)) ((q::R).drop k))
          rw [E]
          exact J
#print axioms h452NormalizeTallRunVector
end
section
set_option linter.unusedSimpArgs false
theorem h452NormalizeHealthDrop (k i : Nat) (R : List Nat) (L : i<R.length)
    (H : h452NormalizeTallHealth k R) :
    h452NormalizeTallHealth (k*4^i) (R.drop i) := by
  induction i generalizing k R with
  | zero => simpa using H
  | succ i ih =>
    cases R with
    | nil => simp at L
    | cons h R =>
      cases R with
      | nil => simp at L
      | cons q R =>
        have L0 : i<(q::R).length := by simp only [List.length_cons] at L ⊢; omega
        have J := ih (4*k) (q::R) L0 H.2.2
        simpa only [List.drop_succ_cons,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,
          Nat.mul_left_comm] using J

/-- After the guarded descent, the marked coordinate has exact width
39; the virtual unthinned vector still pays for the separate exit. -/
theorem h452NormalizeTallMarkedReady (j : Nat) (A R : List Nat) (L : A.length=j+1)
    (LR : 2≤R.length) (H : h452NormalizeTallHealth 16 (A++(16*4^A.length+9)::R)) :
    ∃ (p r : Nat) (S : List Nat), S≠[] ∧ ClockBudget 148 ((2*r+155)::S) ∧
      clockSweep (16*(4^j-1)) ((A++(16*4^A.length-25)::R).drop j)=
        (2*p+23)::39::(2*r+155)::S := by
  obtain ⟨p,EP⟩ : ∃ p,A.drop j=[p] := List.length_eq_one_iff.mp (by
    simp only [List.length_drop,L]
    omega)
  let m := (4:Nat)^j
  let k := 16*(m-1)
  let v := 64*m+9
  let w := 64*m-25
  have P : 1≤m := Nat.pow_pos (by decide)
  have E1 : 16*4^A.length+9=v := by rw [L,Nat.pow_succ]; dsimp [v,m]; omega
  have E2 : 16*4^A.length-25=w := by rw [L,Nat.pow_succ]; dsimp [w,m]; omega
  have LH : j<(A++(16*4^A.length+9)::R).length := by
    simp only [List.length_append,List.length_cons,L]
    omega
  have G := h452NormalizeHealthDrop 16 j (A++(16*4^A.length+9)::R) LH H
  rw [List.drop_append_of_le_length (show j≤A.length by omega),EP,E1] at G
  change h452NormalizeTallHealth (16*m) (p::v::R) at G
  have E3 : k+16=16*m := by dsimp [k]; omega
  have G' := h452NormalizeHealthSpend k 16 (p::v::R) (by dsimp [k]; omega) (by rwa [E3])
  have E4 : v-4*k=73 := by dsimp [v,k]; omega
  have E5 : w-4*k=39 := by dsimp [w,k]; omega
  have NR : R≠[] := by intro E; simp [E] at LR
  have E6 : clockSweep k (p::v::R)=(p-k)::73::clockSweep (16*k) R := by
    cases R with
    | nil => exact (NR rfl).elim
    | cons h R =>
      change (p-k)::(v-4*k)::clockSweep (4*(4*k)) (h::R) = _
      rw [E4,show 4*(4*k)=16*k by omega]
  have E7 : clockSweep k (p::w::R)=(p-k)::39::clockSweep (16*k) R := by
    cases R with
    | nil => exact (NR rfl).elim
    | cons h R =>
      change (p-k)::(w-4*k)::clockSweep (4*(4*k)) (h::R) = _
      rw [E5,show 4*(4*k)=16*k by omega]
  rw [E6] at G'
  have GR : h452NormalizeTallHealth 256 (clockSweep (16*k) R) := by
    cases D : clockSweep (16*k) R with
    | nil =>
      have Z := clockSweep_length (16*k) R
      rw [D,List.length_nil] at Z
      omega
    | cons h R =>
      rw [D] at G'
      exact G'.2.2.2.2
  have GI : (p-k)%2=1 ∧ 25≤p-k := ⟨G'.1,G'.2.1⟩
  have RD : 2≤(clockSweep (16*k) R).length := by simpa only [clockSweep_length] using LR
  cases E : clockSweep (16*k) R with
  | nil => simp [E] at RD
  | cons q S =>
    rw [E] at GR
    have SN : S≠[] := by intro F; simp [E,F] at RD
    have QI : q%2=1 ∧ 265≤q := by
      cases S with
      | nil => exact (SN rfl).elim
      | cons u S => exact ⟨GR.1,GR.2.1⟩
    let x := (p-k-23)/2
    let y := (q-155)/2
    have X : 2*x+23=p-k := by dsimp [x]; omega
    have Y : 2*y+155=q := by dsimp [y]; omega
    refine ⟨x,y,S,SN,?_,?_⟩
    · rw [Y]
      exact h452NormalizeHealthToBudget 256 148 _ (by decide) GR
    · rw [List.drop_append_of_le_length (show j≤A.length by omega),EP,E2]
      change clockSweep k (p::w::R) = _
      rw [E7,E,X,Y]
#print axioms h452NormalizeTallMarkedReady
end
section
/-- The guarded paid descent and the width-39 exception can be
joined without assuming the intermediate left registers or clock. -/
theorem bH452NormalizeTallRunToFour {n : Nat}
    (j a b : Nat) (A R : List Nat) (T : List (TokL × Nat))
    (L : A.length=j+1) (LR : 2≤R.length) (HA : 1≤a)
    (G : h452NormalizeTallHealth 16 (A++(16*4^A.length+9)::R))
    (H : MacroAt n ⟨.mBR,h452NormalizeTallFrame a b T,
      oddRelayFeed (A++(16*4^A.length-25)::R)⟩) :
    ∃ (t x y p r : Nat) (U : List (TokL × Nat)) (S : List Nat),
      t + 11*j + 72*4^(R.length+2)=72*4^(R.length+2+j) ∧
      S.length+1=R.length ∧ S≠[] ∧
      MacroAt (n+t+2*coreCount (S.length+2)+coreCount (S.length+1)+coreCount S.length+59)
        ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+14)::(.Z,0)::(.W,2*x+7)::
          (.O,1)::(.W,0)::(.Z,0)::(.W,2*y+6)::(.Z,0)::(.W,0)::U,
          (.Z,0)::(.O,0)::(.W,2*r+7)::corePack (clockSweep 592 S)⟩ := by
  let V := A++(16*4^A.length-25)::R
  have LD : V.length=R.length+2+j := by simp only [V,List.length_append,List.length_cons,L]; omega
  have N : R≠[] := by intro E; simp [E] at LR
  have B := h452NormalizeTallRunToMarked j a A R L N HA G
  have E := h452NormalizeTallRunVector j a b V T B (by omega)
  have F := h452NormalizeTallRunClock j a b V T B
  have C := bH452NormalizeTallRun j a b V T B H
  obtain ⟨p,r,S,SN,BR,RR⟩ := h452NormalizeTallMarkedReady j A R L LR G
  cases X : h452NormalizeTallRun j a b V T with
  | mk x P =>
    rcases P with ⟨y,W,U,t⟩
    rw [X] at E F C
    change W=clockSweep (16*(4^j-1)) (V.drop j) at E
    rw [RR] at E
    rw [E,LD] at F
    rw [E] at C
    obtain ⟨S1,T1⟩ := F
    have SL : S.length+1=R.length := by simp only [List.length_cons] at S1; omega
    have EQ : ((2*p+23)::39::(2*r+155)::S).length=R.length+2 := by
      simp only [List.length_cons]
      omega
    rw [EQ] at T1
    exact ⟨t,x,y,p,r,U,S,T1,SL,SN,bH452NormalizeMarkedExitToFour x y p r S U SN BR C⟩
#print axioms bH452NormalizeTallRunToFour
end
end BB6.H452
