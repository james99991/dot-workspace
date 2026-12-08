section
theorem bH452NormalizeElevenOnce {n : Nat} (a b c : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*c+2)::R⟩) :
    MacroAt (n+11) ⟨.mBR,(.O,0)::(.W,2*b+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*c+1)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.O,0)::(.Z,0)::(.W,2*c+2)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.Z,1)::(.W,2*c+2)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mBR,(.O,1)::(.W,2*a+2)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.O,0)::(.Z,1)::(.W,2*c+2)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.W,2*c+2)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mCL,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.O,2)::(.W,2*c+1)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mEL,(.W,2*a+3)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.W,0)::(.O,1)::(.W,2*c+1)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.W,2*a+4)::(.O,1)::(.W,2*c+1)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*b+2)::T,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*c+1)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*b+2)::T,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*c+1)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*b+2)::T,(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*c+1)::R⟩ := .next H9 (by core_step)
  exact .next H10 (by core_step)

#print axioms bH452NormalizeElevenOnce

end
section
/-- Infrastructure for the exact repeated eleven-macro normalization
sweep. It peels four left tokens and deposits two right tokens each time. -/
def h452NormalizeElevenLeft (W : List Nat) (T : List (TokL × Nat)) :=
  W.foldr (fun b V => (.Z,0)::(.W,0)::(.Z,0)::(.W,2*b+2)::V) T

def h452NormalizeElevenWrite (a c : Nat) :
    List Nat → List (TokR × Nat) → Nat × Nat × List (TokR × Nat)
  | [], R => (a,c,R)
  | b::W,R => h452NormalizeElevenWrite b (a+1) W ((.O,1)::(.W,2*c+1)::R)

theorem bH452NormalizeElevenSweep {n : Nat} (a c : Nat) (W : List Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n ⟨.mBR,(.O,0)::(.W,2*a+2)::h452NormalizeElevenLeft W T,
       (.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*c+2)::R⟩) :
    let (b,d,V) := h452NormalizeElevenWrite a c W R
    MacroAt (n+11*W.length)
      ⟨.mBR,(.O,0)::(.W,2*b+2)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*d+2)::V⟩ := by
  induction W generalizing n a c R with
  | nil => simpa [h452NormalizeElevenWrite,h452NormalizeElevenLeft] using H
  | cons b W ih =>
    have J := bH452NormalizeElevenOnce a b c (h452NormalizeElevenLeft W T) R H
    have J' : MacroAt (n+11) ⟨.mBR,(.O,0)::(.W,2*b+2)::h452NormalizeElevenLeft W T,
       (.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*(a+1)+2)::(.O,1)::(.W,2*c+1)::R⟩ := by
      simpa only [Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using J
    have Q := ih b (a+1) ((.O,1)::(.W,2*c+1)::R) J'
    simpa only [h452NormalizeElevenWrite,List.length_cons,Nat.mul_succ,Nat.add_assoc,
      show 11+11*W.length=11*W.length+11 by omega] using Q
#print axioms bH452NormalizeElevenSweep
end
section
theorem h452Normalize33TallLiteral {n : Nat} (a b c d p : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.W,2*p+10)::R⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*p+9)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.O,2)::(.W,2*p+9)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+3)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.W,0)::(.O,1)::(.W,2*p+9)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.W,2*a+4)::(.O,1)::(.W,2*p+9)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,2*b+3)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+9)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*b+2)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+9)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*b+2)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+9)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+9)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,2*p+9)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*p+9)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,2*p+9)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.W,2*a+4)::(.O,1)::(.W,2*p+9)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*p+9)::R⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+9)::R⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+9)::R⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+9)::R⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+9)::R⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,2*p+9)::R⟩ := .next H16 (by core_step)
  exact .next H17 (by core_step)

#print axioms h452Normalize33TallLiteral

theorem h452Normalize33ShortLiteral {n : Nat} (a b c d p : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+2)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.W,2*a+2)::(.O,1)::(.W,2*p+1)::R⟩) :
    MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,2*c+3)::(.O,0)::(.W,2*d)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+2)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.O,2)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+2)::(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.W,0)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*d+1)::T,(.W,2*c+2)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*d+1)::T,(.O,0)::(.W,2*c+2)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*d+1)::T,(.Z,0)::(.W,2*c+2)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*d)::T,(.O,0)::(.Z,0)::(.W,2*c+2)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*d)::T,(.W,2*c+2)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mBR,(.W,2*c+3)::(.O,0)::(.W,2*d)::T,(.O,0)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H8 (by simp [stepMacro,pushWL,pushZ1L,pushOL,pushOR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> split <;> simp_all <;> omega)
  have H10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*c+3)::(.O,0)::(.W,2*d)::T,(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*b+3)::(.Z,0)::(.W,2*c+3)::(.O,0)::(.W,2*d)::T,(.O,1)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*b+3)::(.Z,0)::(.W,2*c+3)::(.O,0)::(.W,2*d)::T,(.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,2*p+1)::R⟩ := .next H11 (by core_step)
  exact .next H12 (by core_step)

#print axioms h452Normalize33ShortLiteral

end
section
set_option linter.unusedSimpArgs false in
/-- One repeat of the long late normalization sweep. It takes one tall
core, 18 literal macros, one short core, and 13 literal macros. The
interior right packet is debited by exactly 48 at its first rail. -/
theorem bH452NormalizeTallShort33 {n : Nat} (a b c d p : Nat)
    (R : List Nat) (T : List (TokL × Nat)) (N : R≠[])
    (B : ClockBudget 48 R)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,2*b+3)::
      (.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T,oddRelayFeed ((2*p+13)::R)⟩) :
    MacroAt (n+coreCount R.length+shortCount (R.length+1)+31)
      ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,2*c+3)::(.O,0)::(.W,2*d)::T,
        oddRelayFeed ((2*a+1)::(2*p+1)::clockSweep 48 R)⟩ := by
  let U := (.O,0)::(.W,2*c+2)::(.Z,1)::(.W,2*d+1)::T
  let X := clockSweep 16 R
  have B16 : ClockBudget 16 R := clockBudgetMono (by decide : 16≤48) R B
  have B0 : ClockBudget 4 ((2*p+13)::R) := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R => exact ⟨by omega,by omega,B16⟩
  have F1 : clockSweep 4 ((2*p+13)::R)=(2*p+9)::X := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R =>
      simp only [X,clockSweep,Nat.reduceMul,List.cons.injEq,and_true]
      omega
  have A1 := h452NormalizeFCore (2*a+2) (2*p+13) R
    ((.Z,0)::(.W,2*b+3)::U) B0 H
  rw [F1] at A1
  have A2 := h452Normalize33TallLiteral a b c d p T (corePack X) (by
    simpa [U,h452NormalizeFCoreOutput,Nat.add_assoc] using A1)
  have B32 : ClockBudget 32 X := clockBudgetSweep 16 32 R (by decide) B
  have NX : X≠[] := by
    intro E
    have L := clockSweep_length 16 R
    rw [←show X=clockSweep 16 R from rfl,E] at L
    exact N (List.length_eq_zero_iff.mp L.symm)
  have B2 : ClockBudget 2 ((2*a+3)::(2*p+9)::X) := by
    cases E : X with
    | nil => exact (NX E).elim
    | cons h T => exact ⟨by omega,by omega,by omega,by omega,E ▸ B32⟩
  obtain ⟨z,S,E,P⟩ := shortCorePlanOfBudget (2*a+3) ((2*p+9)::X) B2
  have AX : MacroAt (n+coreCount R.length+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::
      (.W,2*b+1)::U,oddRelayFeed ((2*a+3)::(2*p+9)::X)⟩ := A2
  have A3 := (P.run (2*b+1) _ U AX).1
  change MacroAt (n+coreCount R.length+18+shortCount ((2*p+9)::X).length)
    ⟨.mBR,(.O,1)::(.W,2*b+2)::U,h452NormalizeFCoreOutput (z::S)⟩ at A3
  rw [←E] at A3
  have F2 : clockSweep 2 ((2*a+3)::(2*p+9)::X)=
      (2*a+1)::(2*p+1)::clockSweep 48 R := by
    cases E' : X with
    | nil => exact (NX E').elim
    | cons h V =>
      have F : clockSweep 2 ((2*a+3)::(2*p+9)::h::V)=
          (2*a+1)::(2*p+1)::clockSweep 32 (h::V) := by
        simp only [clockSweep,Nat.reduceMul,List.cons.injEq,and_true]
        omega
      rw [F,←E',show X=clockSweep 16 R from rfl,clockSweep_add]
  rw [F2] at A3
  have A4 := h452Normalize33ShortLiteral a b c d p T (corePack (clockSweep 48 R)) (by
    simpa [U,h452NormalizeFCoreOutput,corePack] using A3)
  have L := clockSweep_length 16 R
  rw [←show X=clockSweep 16 R from rfl] at L
  simp only [List.length_cons,L] at A4
  have t : n+coreCount R.length+18+shortCount (R.length+1)+13 =
      n+coreCount R.length+shortCount (R.length+1)+31 := by omega
  simpa only [t,oddRelayFeed,corePack] using A4
#print axioms bH452NormalizeTallShort33
end
section
structure H452Normalize33Tape where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  p : Nat
  R : List Nat

def h452Normalize33Frame (X : H452Normalize33Tape) (W : List Nat)
    (T : List (TokL × Nat)) : Config :=
  ⟨.mBR,(.O,2)::(.W,2*X.a+4)::(.Z,0)::(.W,2*X.b+3)::(.O,0)::(.W,2*X.c+2)::
      (.Z,1)::(.W,2*X.d+1)::W.foldr (fun d U => (.Z,1)::(.W,2*d+1)::U) T,
    oddRelayFeed ((2*X.p+13)::X.R)⟩

def h452Normalize33Advance (X : H452Normalize33Tape) (e : Nat) : H452Normalize33Tape :=
  ⟨X.b-1,X.c,X.d-1,e,X.a-6,(2*X.p+1)::clockSweep 48 X.R⟩

def h452Normalize33Ready (X : H452Normalize33Tape) : Prop :=
  X.R≠[] ∧ ClockBudget 48 X.R ∧ 6≤X.a ∧ 1≤X.b ∧ 1≤X.d

def h452Normalize33Guards (X : H452Normalize33Tape) : List Nat → Prop
  | [] => True
  | e::W => h452Normalize33Ready X ∧ h452Normalize33Guards (h452Normalize33Advance X e) W

def h452Normalize33Result (X : H452Normalize33Tape) : List Nat → H452Normalize33Tape
  | [] => X
  | e::W => h452Normalize33Result (h452Normalize33Advance X e) W

theorem h452Normalize33OneTime (r : Nat) :
    coreCount r+shortCount (r+1)+32+72*4^r=72*4^(r+1) := by
  have C := coreCount_formula r
  have S := shortCount_formula (r+1)
  simp only [Nat.pow_succ,Nat.mul_assoc] at S ⊢
  omega

set_option linter.unusedSimpArgs false in
theorem bH452NormalizeTallShortSweep {n : Nat} (X : H452Normalize33Tape) (W : List Nat)
    (T : List (TokL × Nat)) (G : h452Normalize33Guards X W)
    (H : MacroAt n (h452Normalize33Frame X W T)) :
    ∃ t, t+W.length+72*4^X.R.length=72*4^(X.R.length+W.length) ∧
      MacroAt (n+t) (h452Normalize33Frame (h452Normalize33Result X W) [] T) := by
  induction W generalizing n X with
  | nil => exact ⟨0,by simp,by simpa [h452Normalize33Result] using H⟩
  | cons e W ih =>
    obtain ⟨⟨N,B,A,C,D⟩,G'⟩ := G
    let Y := h452Normalize33Advance X e
    let k := coreCount X.R.length+shortCount (X.R.length+1)+31
    have H' := bH452NormalizeTallShort33 X.a X.b X.c X.d X.p X.R
      ((.Z,1)::(.W,2*e+1)::W.foldr (fun d U => (.Z,1)::(.W,2*d+1)::U) T) N B H
    have J : MacroAt (n+k) (h452Normalize33Frame Y W T) := by
      have E1 : 2*(X.b-1)+4=2*X.b+2 := by omega
      have E2 : 2*(X.d-1)+2=2*X.d := by omega
      have E3 : 2*(X.a-6)+13=2*X.a+1 := by omega
      simpa only [k,Y,h452Normalize33Frame,h452Normalize33Advance,E1,E2,E3,Nat.add_assoc] using H'
    obtain ⟨t,Eq,Q⟩ := ih Y G' J
    have L : Y.R.length=X.R.length+1 := by
      simp only [Y,h452Normalize33Advance,List.length_cons,clockSweep_length]
    have K : k+1+72*4^X.R.length=72*4^(X.R.length+1) := by
      simpa only [k,Nat.add_assoc,Nat.reduceAdd] using h452Normalize33OneTime X.R.length
    rw [L,show X.R.length+1+W.length=X.R.length+(e::W).length by simp; omega] at Eq
    refine ⟨k+t,?_,?_⟩
    · simp only [List.length_cons] at Eq ⊢
      omega
    · simpa only [Nat.add_assoc,h452Normalize33Result,Y] using Q
#print axioms bH452NormalizeTallShortSweep
end
