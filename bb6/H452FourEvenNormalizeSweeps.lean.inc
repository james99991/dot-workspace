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
section
/-- The total initial debit on a surviving first right rail over k
tall/short periods. Deeper coordinates multiply the debit by four. -/
def h452Normalize33Reserve : Nat → Nat
  | 0 => 0
  | k+1 => 12+4*h452Normalize33Reserve k

theorem h452Normalize33ReserveClosed (k : Nat) :
    h452Normalize33Reserve k+4=4*4^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [h452Normalize33Reserve,Nat.pow_succ]
    omega

/-- A new deposited rail must cover all the remaining debits. This test
depends only on the left coordinates, not on the evolving right packet. -/
def h452Normalize33LeftPaid (a b c d : Nat) : List Nat → Prop
  | [] => True
  | e::W =>
    6≤a ∧ 1≤b ∧ 1≤d ∧ h452Normalize33Reserve W.length≤2*a ∧
    h452Normalize33LeftPaid (b-1) c (d-1) e W

private theorem h452Normalize33Debit (p : Nat) (R : List Nat) (N : R≠[]) :
    clockSweep 12 ((2*p+13)::R)=(2*p+1)::clockSweep 48 R := by
  cases R with
  | nil => exact (N rfl).elim
  | cons h R =>
    simp only [clockSweep,Nat.reduceMul,List.cons.injEq,and_true]
    omega

theorem h452Normalize33GuardsOfReserve (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[])
    (B : ClockBudget (h452Normalize33Reserve W.length) ((2*X.p+13)::X.R))
    (L : h452Normalize33LeftPaid X.a X.b X.c X.d W) :
    h452Normalize33Guards X W := by
  induction W generalizing X with
  | nil => exact True.intro
  | cons e W ih =>
    obtain ⟨A,C,D,Pay,Left⟩ := L
    let V := (2*X.p+13)::X.R
    let J := h452Normalize33Reserve W.length
    have B' : ClockBudget (12+4*J) V := B
    have B48 : ClockBudget 48 X.R := by
      cases X with
      | mk a b c d p R =>
        cases R with
        | nil => exact (N rfl).elim
        | cons h R =>
        -- The head and tail of the nonempty list split the original budget.
          have Tail : ClockBudget (4*(12+4*J)) (h::R) := (show ClockBudget (12+4*J) ((2*p+13)::h::R) from B).2.2
          exact clockBudgetMono (by omega : 48≤4*(12+4*J)) _ Tail
    have Surv := clockBudgetSweep 12 (4*J) V (by decide) B'
    change ClockBudget (4*J) (clockSweep 12 ((2*X.p+13)::X.R)) at Surv
    rw [h452Normalize33Debit X.p X.R N] at Surv
    let Y := h452Normalize33Advance X e
    have NY : Y.R≠[] := by simp [Y,h452Normalize33Advance]
    have BY : ClockBudget J ((2*Y.p+13)::Y.R) := by
      have K : 2*(X.a-6)+13=2*X.a+1 := by omega
      change ClockBudget J ((2*(X.a-6)+13)::(2*X.p+1)::clockSweep 48 X.R)
      rw [K]
      exact ⟨by omega,by dsimp [J] at *; omega,Surv⟩
    exact ⟨⟨N,B48,A,C,D⟩,ih Y NY BY Left⟩
#print axioms h452Normalize33GuardsOfReserve
end
section
def h452Normalize33Writes (a b c d : Nat) : List Nat → List Nat
  | [] => []
  | e::W => (2*a+1)::h452Normalize33Writes (b-1) c (d-1) e W

def h452Normalize33Age (i : Nat) : List Nat → List Nat
  | [] => []
  | v::V => (v-h452Normalize33Reserve i)::h452Normalize33Age (i+1) V

private theorem h452Normalize33AgeSnoc (i v : Nat) (V : List Nat) :
    h452Normalize33Age i (V++[v]) =
      h452Normalize33Age i V++[v-h452Normalize33Reserve (i+V.length)] := by
  induction V generalizing i with
  | nil => simp [h452Normalize33Age]
  | cons h V ih =>
    simp only [List.cons_append,h452Normalize33Age,ih,List.length_cons]
    rw [show i+1+V.length=i+(V.length+1) by omega]

private theorem h452Normalize33WritesLength (a b c d : Nat) (W : List Nat) :
    (h452Normalize33Writes a b c d W).length=W.length := by
  induction W generalizing a b c d with
  | nil => rfl
  | cons e W ih => simp only [h452Normalize33Writes,List.length_cons,ih]

private theorem h452Normalize33SweepZero (R : List Nat) : clockSweep 0 R=R := by
  induction R with
  | nil => rfl
  | cons h R ih => cases R <;> simp [clockSweep,ih]

/-- At the end of the sweep, the aged deposits appear in reverse
order followed by the old (weighted-swept) packet. -/
theorem h452Normalize33Vector (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[]) (P : h452Normalize33LeftPaid X.a X.b X.c X.d W) :
    let Y := h452Normalize33Result X W
    (2*Y.p+13)::Y.R =
      h452Normalize33Age 0 (h452Normalize33Writes X.a X.b X.c X.d W).reverse ++
      clockSweep (h452Normalize33Reserve W.length) ((2*X.p+13)::X.R) := by
  induction W generalizing X with
  | nil => simp [h452Normalize33Result,h452Normalize33Writes,h452Normalize33Age,
      h452Normalize33Reserve,h452Normalize33SweepZero]
  | cons e W ih =>
    obtain ⟨A,B,C,D,P'⟩ := P
    let Z := h452Normalize33Advance X e
    let V := h452Normalize33Writes Z.a Z.b Z.c Z.d W
    let J := h452Normalize33Reserve W.length
    have NZ : Z.R≠[] := by simp [Z,h452Normalize33Advance]
    have T := ih Z NZ P'
    have M : (2*Z.p+13)::Z.R=(2*X.a+1)::clockSweep 12 ((2*X.p+13)::X.R) := by
      rw [h452Normalize33Debit X.p X.R N]
      change (2*(X.a-6)+13)::(2*X.p+1)::clockSweep 48 X.R=_
      rw [show 2*(X.a-6)+13=2*X.a+1 by omega]
    have Q : clockSweep J ((2*Z.p+13)::Z.R) =
        (2*X.a+1-J)::clockSweep (12+4*J) ((2*X.p+13)::X.R) := by
      rw [M]
      let S := clockSweep 12 ((2*X.p+13)::X.R)
      have NN : S≠[] := by
        intro F
        have K := clockSweep_length 12 ((2*X.p+13)::X.R)
        change S.length=_ at K
        simp [F] at K
      change clockSweep J ((2*X.a+1)::S)=_
      cases E : S with
      | nil => exact (NN E).elim
      | cons h R =>
        have F : clockSweep J ((2*X.a+1)::h::R)=(2*X.a+1-J)::clockSweep (4*J) (h::R) := rfl
        rw [F,←E,show S=clockSweep 12 ((2*X.p+13)::X.R) from rfl,clockSweep_add]
    change (2*(h452Normalize33Result Z W).p+13)::(h452Normalize33Result Z W).R =
      h452Normalize33Age 0 ((2*X.a+1)::V).reverse ++
        clockSweep (12+4*J) ((2*X.p+13)::X.R)
    change (2*(h452Normalize33Result Z W).p+13)::(h452Normalize33Result Z W).R =
       h452Normalize33Age 0 V.reverse ++ clockSweep J ((2*Z.p+13)::Z.R) at T
    rw [T,Q,List.reverse_cons,h452Normalize33AgeSnoc,
      List.length_reverse,show V.length=W.length from h452Normalize33WritesLength _ _ _ _ _,Nat.zero_add,
      List.append_assoc]
    rfl
#print axioms h452Normalize33Vector
end
section
theorem h452NormalizeTurnTopL18 {n : Nat} (a b p : Nat) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+17)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,0)::(.O,1)::[],(.W,2*p+58)::R⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+17)::(.O,1)::(.W,2*p+57)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+17)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,0)::(.O,1)::[],(.O,2)::(.W,2*p+57)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+17)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*p+57)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,0)::(.O,1)::[],(.W,2*a+18)::(.O,1)::(.W,2*p+57)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,2*b+5)::(.O,0)::(.W,0)::(.O,1)::[],(.O,0)::(.W,2*a+18)::(.O,1)::(.W,2*p+57)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*b+4)::(.O,0)::(.W,0)::(.O,1)::[],(.O,0)::(.W,2*a+18)::(.O,1)::(.W,2*p+57)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*b+4)::(.O,0)::(.W,0)::(.O,1)::[],(.Z,0)::(.W,2*a+18)::(.O,1)::(.W,2*p+57)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+18)::(.O,1)::(.W,2*p+57)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.O,0)::(.Z,0)::(.W,2*a+18)::(.O,1)::(.W,2*p+57)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.Z,1)::(.W,2*a+18)::(.O,1)::(.W,2*p+57)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.O,0)::(.Z,1)::(.W,2*a+18)::(.O,1)::(.W,2*p+57)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.W,2*a+18)::(.O,1)::(.W,2*p+57)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.O,2)::(.W,2*a+17)::(.O,1)::(.W,2*p+57)::R⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*a+17)::(.O,1)::(.W,2*p+57)::R⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.W,1)::(.O,1)::(.W,2*a+17)::(.O,1)::(.W,2*p+57)::R⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.W,1)::(.O,1)::(.W,2*a+17)::(.O,1)::(.W,2*p+57)::R⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.O,1)::(.W,2*a+17)::(.O,1)::(.W,2*p+57)::R⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,0)::(.O,1)::[],(.Z,0)::(.O,0)::(.W,2*a+17)::(.O,1)::(.W,2*p+57)::R⟩ := .next H16 (by core_step)
  exact .next H17 (by core_step)

#print axioms h452NormalizeTurnTopL18

theorem h452NormalizeTurnTopL10 {n : Nat} (a b p : Nat) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+4)::(.O,0)::(.W,0)::(.O,1)::[],(.W,2*a+16)::(.O,1)::(.W,2*p+49)::R⟩) :
    MacroAt (n+10) ⟨.mBR,(.O,2)::(.W,2*b+4)::(.Z,0)::(.W,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+15)::(.O,1)::(.W,2*p+49)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+4)::(.O,0)::(.W,0)::(.O,1)::[],(.O,2)::(.W,2*a+15)::(.O,1)::(.W,2*p+49)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+4)::(.O,0)::(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*a+15)::(.O,1)::(.W,2*p+49)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,0)::(.O,1)::[],(.W,2*b+5)::(.O,1)::(.W,2*a+15)::(.O,1)::(.W,2*p+49)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mEL,(.O,1)::[],(.W,0)::(.Z,0)::(.W,2*b+5)::(.O,1)::(.W,2*a+15)::(.O,1)::(.W,2*p+49)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::[],(.W,0)::(.Z,0)::(.W,2*b+5)::(.O,1)::(.W,2*a+15)::(.O,1)::(.W,2*p+49)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mBR,(.W,0)::[],(.O,0)::(.Z,0)::(.W,2*b+5)::(.O,1)::(.W,2*a+15)::(.O,1)::(.W,2*p+49)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::[],(.W,2*b+5)::(.O,1)::(.W,2*a+15)::(.O,1)::(.W,2*p+49)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,2*b+5)::(.Z,0)::(.W,0)::[],(.O,1)::(.W,2*a+15)::(.O,1)::(.W,2*p+49)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,2*b+5)::(.Z,0)::(.W,0)::[],(.Z,0)::(.O,0)::(.W,2*a+15)::(.O,1)::(.W,2*p+49)::R⟩ := .next H8 (by core_step)
  exact .next H9 (by core_step)

#print axioms h452NormalizeTurnTopL10

theorem h452NormalizeTurnTopL29 {n : Nat} (a b p : Nat) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+3)::(.Z,0)::(.W,0)::[],(.W,2*a+12)::(.O,1)::(.W,2*p+33)::R⟩) :
    MacroAt (n+29) ⟨.mBR,(.O,2)::(.W,2*b+3)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+3)::(.Z,0)::(.W,0)::[],(.O,2)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+3)::(.Z,0)::(.W,0)::[],(.W,0)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::[],(.W,2*b+4)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,0)::[],(.O,0)::(.W,2*b+4)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::[],(.O,0)::(.W,2*b+4)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::[],(.Z,0)::(.W,2*b+4)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+4)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2*b+4)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::[],(.Z,1)::(.W,2*b+4)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,1)::[],(.O,0)::(.Z,1)::(.W,2*b+4)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::[],(.W,2*b+4)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::[],(.O,2)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::[],(.W,0)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,[],(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mCL,[],(.O,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::[],(.O,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::[],(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H16 (by core_step)
  have H18 : MacroAt (n+18) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H17 (by core_step)
  have H19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H18 (by core_step)
  have H20 : MacroAt (n+20) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H19 (by core_step)
  have H21 : MacroAt (n+21) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H20 (by core_step)
  have H22 : MacroAt (n+22) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H21 (by core_step)
  have H23 : MacroAt (n+23) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H22 (by core_step)
  have H24 : MacroAt (n+24) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H23 (by core_step)
  have H25 : MacroAt (n+25) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H24 (by core_step)
  have H26 : MacroAt (n+26) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*b+3)::(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H25 (by core_step)
  have H27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H26 (by core_step)
  have H28 : MacroAt (n+28) ⟨.mFL,(.O,0)::(.W,2*b+4)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*a+11)::(.O,1)::(.W,2*p+33)::R⟩ := .next H27 (by core_step)
  exact .next H28 (by core_step)

#print axioms h452NormalizeTurnTopL29

theorem h452NormalizeTurnTopL7 {n : Nat} (a b p : Nat) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*a+8)::(.O,1)::(.W,2*p+17)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+7)::(.O,1)::(.W,2*p+17)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,2*a+7)::(.O,1)::(.W,2*p+17)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+2)::(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,2*p+17)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*b+3)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,2*p+17)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*b+3)::(.O,1)::(.W,2*a+7)::(.O,1)::(.W,2*p+17)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*b+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,1)::(.W,2*a+7)::(.O,1)::(.W,2*p+17)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*b+3)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.Z,0)::(.O,0)::(.W,2*a+7)::(.O,1)::(.W,2*p+17)::R⟩ := .next H5 (by core_step)
  exact .next H6 (by core_step)

#print axioms h452NormalizeTurnTopL7

theorem h452NormalizeTurnTopL39 {n : Nat} (a b p : Nat) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*a+4)::(.O,1)::(.W,2*p+1)::R⟩) :
    MacroAt (n+39) ⟨.mFL,(.O,0)::(.Z,2)::(.W,2*b+1)::(.Z,1)::(.W,1)::(.O,1)::[],(.Z,0)::(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*p+1)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+1)::(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.O,0)::[],(.W,2*b+2)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,0)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*b+2)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.Z,0)::(.O,0)::[],(.O,0)::(.W,2*b+2)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.Z,0)::(.O,0)::[],(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,1)::[],(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::[],(.O,0)::(.Z,0)::(.W,2*b+2)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::[],(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,2)::[],(.O,0)::(.Z,1)::(.W,2*b+2)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,0)::[],(.W,2*b+2)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,0)::[],(.O,2)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,0)::[],(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mCL,[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::[],(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::[],(.Z,1)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H16 (by core_step)
  have H18 : MacroAt (n+18) ⟨.mBR,(.O,0)::[],(.O,0)::(.Z,1)::(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H17 (by core_step)
  have H19 : MacroAt (n+19) ⟨.mBR,(.O,1)::(.Z,0)::(.O,0)::[],(.W,1)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H18 (by core_step)
  have H20 : MacroAt (n+20) ⟨.mCL,(.O,1)::(.Z,0)::(.O,0)::[],(.O,2)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H19 (by core_step)
  have H21 : MacroAt (n+21) ⟨.mEL,(.Z,0)::(.O,0)::[],(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H20 (by core_step)
  have H22 : MacroAt (n+22) ⟨.mCL,(.O,0)::[],(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H21 (by core_step)
  have H23 : MacroAt (n+23) ⟨.mBR,[],(.O,1)::(.W,0)::(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H22 (by core_step)
  have H24 : MacroAt (n+24) ⟨.mAR,(.O,0)::(.W,0)::[],(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H23 (by core_step)
  have H25 : MacroAt (n+25) ⟨.mFL,(.O,0)::(.W,0)::[],(.Z,0)::(.O,0)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H24 (by core_step)
  have H26 : MacroAt (n+26) ⟨.mBR,(.O,2)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H25 (by core_step)
  have H27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::[],(.O,0)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H26 (by core_step)
  have H28 : MacroAt (n+28) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::[],(.Z,0)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H27 (by core_step)
  have H29 : MacroAt (n+29) ⟨.mBR,(.O,3)::[],(.O,0)::(.Z,0)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H28 (by core_step)
  have H30 : MacroAt (n+30) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::[],(.W,0)::(.O,1)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H29 (by core_step)
  have H31 : MacroAt (n+31) ⟨.mBR,(.W,1)::(.O,1)::[],(.O,2)::(.W,2*b+1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H30 (by core_step)
  have H32 : MacroAt (n+32) ⟨.mFL,(.O,0)::(.Z,2)::(.W,1)::(.O,1)::[],(.Z,0)::(.O,0)::(.W,2*b)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H31 (by core_step)
  have H33 : MacroAt (n+33) ⟨.mBR,(.O,0)::(.Z,1)::(.W,1)::(.O,1)::[],(.O,0)::(.Z,0)::(.O,0)::(.W,2*b)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H32 (by core_step)
  have H34 : MacroAt (n+34) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::(.W,1)::(.O,1)::[],(.O,0)::(.W,2*b)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H33 (by core_step)
  have H35 : MacroAt (n+35) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::(.W,1)::(.O,1)::[],(.Z,0)::(.W,2*b)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H34 (by core_step)
  have H36 : MacroAt (n+36) ⟨.mBR,(.O,1)::(.Z,1)::(.W,1)::(.O,1)::[],(.O,0)::(.Z,0)::(.W,2*b)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H35 (by core_step)
  have H37 : MacroAt (n+37) ⟨.mAR,(.O,0)::(.W,0)::(.Z,1)::(.W,1)::(.O,1)::[],(.W,2*b)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H36 (by core_step)
  have H38 : MacroAt (n+38) ⟨.mBR,(.W,2*b+1)::(.Z,1)::(.W,1)::(.O,1)::[],(.O,2)::(.W,2*a+3)::(.O,1)::(.W,2*p+1)::R⟩ := .next H37 (by simp [stepMacro,pushWL,pushZ1L,pushOL,pushOR,Nat.add_assoc] <;> split <;> simp_all <;> omega)
  exact .next H38 (by core_step)

#print axioms h452NormalizeTurnTopL39

end
section
private theorem h452NormalizeTurnShortCore {n : Nat} (a p : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (B : ClockBudget 2 (p::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,oddRelayFeed (p::R)⟩) :
    MacroAt (n+shortCount R.length)
      ⟨.mBR,(.O,1)::(.W,a+1)::T,h452NormalizeFCoreOutput (clockSweep 2 (p::R))⟩ := by
  obtain ⟨z,S,E,P⟩ := shortCorePlanOfBudget p R B
  rw [E]
  exact (P.run a n T H).1

private theorem h452NormalizeTurnPairSweep (k a p : Nat) (R : List Nat) (N : R≠[]) :
    clockSweep k (a::p::R)=(a-k)::(p-4*k)::clockSweep (16*k) R := by
  cases R with
  | nil => exact (N rfl).elim
  | cons h R =>
    simp only [clockSweep,Nat.mul_assoc,Nat.reduceMul]
    rw [show 4*(4*k)=16*k by omega]

private theorem h452NormalizeTurnPairBudget (k a p : Nat) (R : List Nat) (N : R≠[])
    (B : ClockBudget (16*k) R) (A : a%2=1) (P : p%2=1) (L : k+1≤a) (Q : 4*k+1≤p) :
    ClockBudget k (a::p::R) := by
  cases R with
  | nil => exact (N rfl).elim
  | cons h R =>
    exact ⟨A,L,P,Q,by simpa only [show 4*(4*k)=16*k by omega] using B⟩

set_option linter.unusedSimpArgs false in
/-- The common 108 counted calls at the upper end of each of the
three long normalization rounds. In physical widths its first
new right word is a−16 and the old packet pays 60. -/
theorem bH452NormalizeEndOfSweepToTurn {n : Nat} (a b p : Nat) (R : List Nat) (N : R≠[])
    (B : ClockBudget 240 R)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+18)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,0)::(.O,1)::[],
      oddRelayFeed ((2*p+61)::R)⟩) :
    MacroAt (n+(1080*4^R.length+14))
      ⟨.mFL,(.O,0)::(.Z,2)::(.W,2*b+1)::(.Z,1)::(.W,1)::(.O,1)::[],
        (.Z,0)::(.O,0)::(.W,2*a+2)::corePack ((2*p+1)::clockSweep 240 R)⟩ := by
  let X := fun k => clockSweep k R
  have NX (k : Nat) : X k ≠ [] := by
    intro E
    have L := clockSweep_length k R
    change (X k).length=R.length at L
    rw [E] at L
    exact N (List.length_eq_zero_iff.mp L.symm)
  have D (k j : Nat) (K : k+j≤240) (Even : k%2=0) : ClockBudget j (X k) :=
    clockBudgetSweep k j R Even (clockBudgetMono K R B)
  have F (k : Nat) : (X k).length=R.length := clockSweep_length k R
  have B0 : ClockBudget 4 ((2*p+61)::R) := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R => exact ⟨by omega,by omega,clockBudgetMono (by decide : 16≤240) _ B⟩
  have S1 : clockSweep 4 ((2*p+61)::R)=(2*p+57)::X 16 := by
    cases R with
    | nil => exact (N rfl).elim
    | cons h R =>
      simp only [X,clockSweep,Nat.reduceMul,List.cons.injEq,and_true]
      omega
  have A1 := h452NormalizeFCore (2*a+16) (2*p+61) R
      [(.Z,0),(.W,2*b+5),(.O,0),(.W,0),(.O,1)] B0 H
  rw [S1] at A1
  have A2 := h452NormalizeTurnTopL18 a b p (corePack (X 16)) (by
    simpa [h452NormalizeFCoreOutput,Nat.add_assoc] using A1)
  have B2 : ClockBudget 2 ((2*a+17)::(2*p+57)::X 16) := by
    apply h452NormalizeTurnPairBudget _ _ _ _ (NX 16)
    · exact D 16 32 (by decide) (by decide)
    all_goals omega
  have A3 := h452NormalizeTurnShortCore (2*b+3) (2*a+17) ((2*p+57)::X 16)
    [(.O,0),(.W,0),(.O,1)] B2 A2
  rw [h452NormalizeTurnPairSweep _ _ _ _ (NX 16)] at A3
  have X48 : clockSweep 32 (X 16)=X 48 := by simp [X,clockSweep_add]
  rw [X48] at A3
  have A4 := h452NormalizeTurnTopL10 a b p (corePack (X 48)) (by
    simp only [h452NormalizeFCoreOutput,corePack] at A3
    have E1 : 2*a+17-2+1=2*a+16 := by omega
    have E2 : 2*p+57-4*2=2*p+49 := by omega
    simpa only [E1,E2] using A3)
  have B3 : ClockBudget 4 ((2*a+15)::(2*p+49)::X 48) := by
    apply h452NormalizeTurnPairBudget _ _ _ _ (NX 48)
    · exact D 48 64 (by decide) (by decide)
    all_goals omega
  have A5 := h452NormalizeFCore (2*b+2) (2*a+15) ((2*p+49)::X 48)
    [(.Z,0),(.W,0)] B3 A4
  rw [h452NormalizeTurnPairSweep _ _ _ _ (NX 48)] at A5
  have X112 : clockSweep 64 (X 48)=X 112 := by simp [X,clockSweep_add]
  rw [X112] at A5
  have A6 := h452NormalizeTurnTopL29 a b p (corePack (X 112)) (by
    simp only [h452NormalizeFCoreOutput,corePack] at A5
    have E1 : 2*a+15-4+1=2*a+12 := by omega
    have E2 : 2*p+49-4*4=2*p+33 := by omega
    simpa only [E1,E2,Nat.add_assoc,Nat.reduceAdd] using A5)
  have B4 : ClockBudget 4 ((2*a+11)::(2*p+33)::X 112) := by
    apply h452NormalizeTurnPairBudget _ _ _ _ (NX 112)
    · exact D 112 64 (by decide) (by decide)
    all_goals omega
  have A7 := h452NormalizeFCore (2*b+1) (2*a+11) ((2*p+33)::X 112)
    [(.O,1),(.W,0),(.Z,0),(.O,0)] B4 A6
  rw [h452NormalizeTurnPairSweep _ _ _ _ (NX 112)] at A7
  have X176 : clockSweep 64 (X 112)=X 176 := by simp [X,clockSweep_add]
  rw [X176] at A7
  have A8 := h452NormalizeTurnTopL7 a b p (corePack (X 176)) (by
    simp only [h452NormalizeFCoreOutput,corePack] at A7
    have E1 : 2*a+11-4+1=2*a+8 := by omega
    have E2 : 2*p+33-4*4=2*p+17 := by omega
    simpa only [E1,E2,Nat.add_assoc,Nat.reduceAdd] using A7)
  have B5 : ClockBudget 4 ((2*a+7)::(2*p+17)::X 176) := by
    apply h452NormalizeTurnPairBudget _ _ _ _ (NX 176)
    · exact D 176 64 (by decide) (by decide)
    all_goals omega
  have A9 := h452NormalizeFCore (2*b) (2*a+7) ((2*p+17)::X 176)
    [(.Z,0),(.W,0),(.Z,0),(.O,0)] B5 A8
  rw [h452NormalizeTurnPairSweep _ _ _ _ (NX 176)] at A9
  have X240 : clockSweep 64 (X 176)=X 240 := by simp [X,clockSweep_add]
  rw [X240] at A9
  have A10 := h452NormalizeTurnTopL39 a b p (corePack (X 240)) (by
    simp only [h452NormalizeFCoreOutput,corePack] at A9
    have E1 : 2*a+7-4+1=2*a+4 := by omega
    have E2 : 2*p+17-4*4=2*p+1 := by omega
    simpa only [E1,E2] using A9)
  simp only [List.length_cons,F] at A10
  have Q : coreCount R.length+shortCount (R.length+1)+3*coreCount (R.length+1)+103 =
      1080*4^R.length+14 := by
    have C := coreCount_formula R.length
    have C' := coreCount_formula (R.length+1)
    have S := shortCount_formula (R.length+1)
    simp only [Nat.pow_succ] at C' S
    omega
  have W : n+coreCount R.length+18+shortCount (R.length+1)+10+
      coreCount (R.length+1)+29+coreCount (R.length+1)+7+coreCount (R.length+1)+39 =
      n+(1080*4^R.length+14) := by omega
  rw [←W]
  simpa only [X,corePack,Nat.add_assoc] using A10
#print axioms bH452NormalizeEndOfSweepToTurn
end
namespace NormalizeTurn
theorem bH452PostBandTurn7 {n : Nat} (a b : Nat) (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n ⟨.mFL,(.O,0)::(.Z,2)::T,(.Z,0)::(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩) :
    MacroAt (n+7) ⟨.mFL,(.O,0)::(.Z,2)::(.W,2*a+3)::(.Z,1)::T,(.Z,0)::(.O,0)::(.W,2*b+2)::R⟩ := by
  have H1 : MacroAt (n+1) ⟨.mBR,(.O,0)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mBR,(.O,1)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,0)::(.Z,1)::T,(.W,2*a+2)::(.O,1)::(.W,2*b+3)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mBR,(.W,2*a+3)::(.Z,1)::T,(.O,2)::(.W,2*b+3)::R⟩ := .next H5 (by simp [stepMacro,pushWL,pushZ1L,pushOL,pushOR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> split <;> simp_all <;> omega)
  exact .next H6 (by core_step)

#print axioms bH452PostBandTurn7

theorem bH452PostBandTurnLast {n : Nat} (a : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mFL,(.O,0)::(.Z,2)::T,(.Z,0)::(.O,0)::(.W,2*a+2)::[]⟩) :
    MacroAt (n+7) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::T,[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mBR,(.O,0)::(.Z,1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+2)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.O,0)::(.W,2*a+2)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::T,(.Z,0)::(.W,2*a+2)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mBR,(.O,1)::(.Z,1)::T,(.O,0)::(.Z,0)::(.W,2*a+2)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,0)::(.Z,1)::T,(.W,2*a+2)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mBR,(.W,2*a+3)::(.Z,1)::T,(.O,0)::[]⟩ := .next H5 (by simp [stepMacro,pushWL,pushZ1L,pushOL,pushOR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> split <;> simp_all <;> omega)
  exact .next H6 (by core_step)

#print axioms bH452PostBandTurnLast



def h452PostBandTurnStack (W : List Nat) (T : List (TokL × Nat)) :=
  W.foldr (fun a L => (.W,2*a+3)::(.Z,1)::L) T

/-- Rotate all right widths back to the left. The last width
uses a different terminal step and leaves exactly empty right. -/
theorem bH452PostBandTurnAll {n : Nat} (a : Nat) (W : List Nat) (T : List (TokL × Nat))
    (H : MacroAt n ⟨.mFL,(.O,0)::(.Z,2)::T,
      (.Z,0)::(.O,0)::(.W,2*a+2)::corePack (W.map (fun b => 2*b+3))⟩) :
    MacroAt (n+7*(W.length+1))
      ⟨.mAR,(.O,0)::(.Z,0)::h452PostBandTurnStack ((a::W).reverse) T,[]⟩ := by
  induction W generalizing n a T with
  | nil => exact bH452PostBandTurnLast a T H
  | cons b W ih =>
    have C := bH452PostBandTurn7 a b T (corePack (W.map (fun b => 2*b+3))) H
    have D := ih b ((.W,2*a+3)::(.Z,1)::T) C
    simpa only [List.reverse_cons,List.length_cons,h452PostBandTurnStack,List.foldr_append,List.foldr_cons,
      List.foldr_nil,show n+7+7*(W.length+1)=n+7*(W.length+1+1) by omega] using D

end NormalizeTurn
section
/-- Finish the common top connector and rotate its whole right
packet back to the left, taking exactly seven macros per width. -/
theorem bH452NormalizeEndOfSweepThroughTurn {n : Nat} (a b p : Nat) (R : List Nat)
    (N : R≠[]) (B : ClockBudget 240 R)
    (Odd : ∀ w∈(2*p+1)::clockSweep 240 R, w%2=1 ∧ 3≤w)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,2*a+18)::(.Z,0)::(.W,2*b+5)::(.O,0)::(.W,0)::(.O,1)::[],
      oddRelayFeed ((2*p+61)::R)⟩) :
    let V := ((2*p+1)::clockSweep 240 R).map (fun w => (w-3)/2)
    MacroAt (n+(1080*4^R.length+14)+7*(R.length+2))
      ⟨.mAR,(.O,0)::(.Z,0)::NormalizeTurn.h452PostBandTurnStack ((a::V).reverse)
        [(.W,2*b+1),(.Z,1),(.W,1),(.O,1)],[]⟩ := by
  let U := (2*p+1)::clockSweep 240 R
  let V := U.map (fun w => (w-3)/2)
  have E : V.map (fun w => 2*w+3)=U := by
    change (U.map (fun w => (w-3)/2)).map (fun w => 2*w+3)=U
    rw [List.map_map]
    calc
      _ = U.map id := by
        apply List.map_congr_left
        intro w M
        have K := Odd w M
        dsimp
        omega
      _ = _ := List.map_id _
  have K := bH452NormalizeEndOfSweepToTurn a b p R N B H
  have P := NormalizeTurn.bH452PostBandTurnAll a V
    [(.W,2*b+1),(.Z,1),(.W,1),(.O,1)] (by rwa [E])
  have L : V.length+1=R.length+2 := by
    simp only [V,U,List.length_map,List.length_cons,clockSweep_length] <;> omega
  rw [L] at P
  exact P
#print axioms bH452NormalizeEndOfSweepThroughTurn
end
section
theorem h452NormalizeEmptyL50 {n : Nat} (a b c : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+5)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,[]⟩) :
    MacroAt (n+50) ⟨.mBR,(.O,2)::(.W,2*a+5)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,1)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mBR,(.O,1)::(.Z,0)::(.W,2*a+5)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mCL,(.O,1)::(.Z,0)::(.W,2*a+5)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*a+5)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,2*a+5)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.W,0)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*a+4)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.W,0)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*a+4)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.Z,0)::(.W,0)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,0)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.W,0)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.Z,1)::(.W,0)::[]⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,1)::(.W,0)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,2)::[]⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::(.O,1)::[]⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,1)::(.O,1)::[]⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,1)::(.O,1)::[]⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,1)::[]⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.Z,0)::(.O,0)::[]⟩ := .next H16 (by core_step)
  have H18 : MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.O,0)::[]⟩ := .next H17 (by core_step)
  have H19 : MacroAt (n+19) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::[]⟩ := .next H18 (by core_step)
  have H20 : MacroAt (n+20) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next H19 (by core_step)
  have H21 : MacroAt (n+21) ⟨.mBR,(.O,3)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::[]⟩ := .next H20 (by core_step)
  have H22 : MacroAt (n+22) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next H21 (by core_step)
  have H23 : MacroAt (n+23) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next H22 (by core_step)
  have H24 : MacroAt (n+24) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::[]⟩ := .next H23 (by core_step)
  have H25 : MacroAt (n+25) ⟨.mEL,(.W,0)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::[]⟩ := .next H24 (by core_step)
  have H26 : MacroAt (n+26) ⟨.mEL,(.O,1)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,1)::[]⟩ := .next H25 (by core_step)
  have H27 : MacroAt (n+27) ⟨.mAR,(.O,0)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,1)::[]⟩ := .next H26 (by core_step)
  have H28 : MacroAt (n+28) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next H27 (by core_step)
  have H29 : MacroAt (n+29) ⟨.mBR,(.O,1)::(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,[]⟩ := .next H28 (by core_step)
  have H30 : MacroAt (n+30) ⟨.mCL,(.O,1)::(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::[]⟩ := .next H29 (by core_step)
  have H31 : MacroAt (n+31) ⟨.mEL,(.W,1)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::[]⟩ := .next H30 (by core_step)
  have H32 : MacroAt (n+32) ⟨.mEL,(.Z,0)::(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,2)::[]⟩ := .next H31 (by core_step)
  have H33 : MacroAt (n+33) ⟨.mCL,(.W,0)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.W,2)::[]⟩ := .next H32 (by core_step)
  have H34 : MacroAt (n+34) ⟨.mAR,(.O,2)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.W,2)::[]⟩ := .next H33 (by core_step)
  have H35 : MacroAt (n+35) ⟨.mFL,(.O,2)::(.Z,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.Z,0)::(.W,2)::[]⟩ := .next H34 (by core_step)
  have H36 : MacroAt (n+36) ⟨.mBR,(.O,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2)::[]⟩ := .next H35 (by core_step)
  have H37 : MacroAt (n+37) ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.W,2)::[]⟩ := .next H36 (by core_step)
  have H38 : MacroAt (n+38) ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.Z,1)::(.W,2)::[]⟩ := .next H37 (by core_step)
  have H39 : MacroAt (n+39) ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,1)::(.W,2)::[]⟩ := .next H38 (by core_step)
  have H40 : MacroAt (n+40) ⟨.mBR,(.O,1)::(.W,2*a+4)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,2)::[]⟩ := .next H39 (by core_step)
  have H41 : MacroAt (n+41) ⟨.mCL,(.O,1)::(.W,2*a+4)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,2)::(.W,1)::[]⟩ := .next H40 (by core_step)
  have H42 : MacroAt (n+42) ⟨.mEL,(.W,2*a+4)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::(.O,1)::(.W,1)::[]⟩ := .next H41 (by core_step)
  have H43 : MacroAt (n+43) ⟨.mEL,(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.W,2*a+5)::(.O,1)::(.W,1)::[]⟩ := .next H42 (by core_step)
  have H44 : MacroAt (n+44) ⟨.mAR,(.O,0)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.W,2*a+5)::(.O,1)::(.W,1)::[]⟩ := .next H43 (by core_step)
  have H45 : MacroAt (n+45) ⟨.mFL,(.O,0)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,1)::[]⟩ := .next H44 (by core_step)
  have H46 : MacroAt (n+46) ⟨.mBR,(.O,2)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::T,(.O,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,1)::[]⟩ := .next H45 (by core_step)
  have H47 : MacroAt (n+47) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::T,(.W,2*a+5)::(.O,1)::(.W,1)::[]⟩ := .next H46 (by core_step)
  have H48 : MacroAt (n+48) ⟨.mAR,(.O,0)::(.W,2*a+6)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::T,(.O,1)::(.W,1)::[]⟩ := .next H47 (by core_step)
  have H49 : MacroAt (n+49) ⟨.mFL,(.O,0)::(.W,2*a+6)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::T,(.Z,0)::(.O,0)::(.W,1)::[]⟩ := .next H48 (by core_step)
  exact .next H49 (by core_step)

#print axioms h452NormalizeEmptyL50

theorem h452NormalizeEmptyL13BeforeTall {n : Nat} (a b c : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::T,(.W,6)::[]⟩) :
    MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*a+4)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,5)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+4)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::T,(.O,2)::(.W,5)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+4)::(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::T,(.W,0)::(.O,1)::(.W,5)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::T,(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*c+1)::T,(.W,2*b)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*c+1)::T,(.O,0)::(.W,2*b)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*c+1)::T,(.Z,0)::(.W,2*b)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*c)::T,(.O,0)::(.Z,0)::(.W,2*b)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*c)::T,(.W,2*b)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mBR,(.W,2*b+1)::(.O,0)::(.W,2*c)::T,(.O,0)::(.Z,0)::(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H8 (by simp [stepMacro,pushWL,pushZ1L,pushOL,pushOR,Nat.add_assoc] <;> split <;> simp_all <;> omega)
  have H10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::T,(.W,2*a+5)::(.O,1)::(.W,5)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::T,(.O,1)::(.W,5)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*a+5)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::T,(.Z,0)::(.O,0)::(.W,5)::[]⟩ := .next H11 (by core_step)
  exact .next H12 (by core_step)

#print axioms h452NormalizeEmptyL13BeforeTall

theorem h452NormalizeEmptyL18 {n : Nat} (a b c d : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.W,10)::[]⟩) :
    MacroAt (n+18) ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.O,2)::(.W,9)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+3)::(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.W,0)::(.O,1)::(.W,9)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,2*b+3)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,2*b+3)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,2*b+2)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,2*b+2)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,3)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.O,0)::(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := .next H12 (by core_step)
  have H14 : MacroAt (n+14) ⟨.mEL,(.O,1)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := .next H13 (by core_step)
  have H15 : MacroAt (n+15) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := .next H14 (by core_step)
  have H16 : MacroAt (n+16) ⟨.mAR,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.O,1)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := .next H15 (by core_step)
  have H17 : MacroAt (n+17) ⟨.mFL,(.O,0)::(.W,1)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.Z,0)::(.O,0)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := .next H16 (by core_step)
  exact .next H17 (by core_step)

#print axioms h452NormalizeEmptyL18

theorem h452NormalizeEmptyL13AfterShort {n : Nat} (a b c d : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*b+2)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.W,2*a+2)::(.O,1)::(.W,17)::[]⟩) :
    MacroAt (n+13) ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,2*c+1)::(.O,0)::(.W,2*d)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*b+2)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.O,2)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*b+2)::(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.W,0)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T,(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mEL,(.Z,1)::(.W,2*d+1)::T,(.W,2*c)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,0)::(.W,2*d+1)::T,(.O,0)::(.W,2*c)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,0)::(.W,2*d+1)::T,(.Z,0)::(.W,2*c)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*d)::T,(.O,0)::(.Z,0)::(.W,2*c)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,2*d)::T,(.W,2*c)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mBR,(.W,2*c+1)::(.O,0)::(.W,2*d)::T,(.O,0)::(.Z,0)::(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H8 (by simp [stepMacro,pushWL,pushZ1L,pushOL,pushOR,Nat.add_assoc] <;> split <;> simp_all <;> omega)
  have H10 : MacroAt (n+10) ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*c+1)::(.O,0)::(.W,2*d)::T,(.W,2*b+3)::(.O,1)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mAR,(.O,0)::(.W,2*b+3)::(.Z,0)::(.W,2*c+1)::(.O,0)::(.W,2*d)::T,(.O,1)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mFL,(.O,0)::(.W,2*b+3)::(.Z,0)::(.W,2*c+1)::(.O,0)::(.W,2*d)::T,(.Z,0)::(.O,0)::(.W,2*a+1)::(.O,1)::(.W,17)::[]⟩ := .next H11 (by core_step)
  exact .next H12 (by core_step)

#print axioms h452NormalizeEmptyL13AfterShort

theorem h452NormalizeEmptyFinalL14 {n : Nat} (a c : Nat) (T : List (TokL × Nat))
    (H0 : MacroAt n ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*c)::T,(.W,10)::[]⟩) :
    MacroAt (n+14) ⟨.mEL,(.O,2)::(.W,2*c)::T,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := by
  have H1 : MacroAt (n+1) ⟨.mCL,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*c)::T,(.O,2)::(.W,9)::[]⟩ := .next H0 (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a+3)::(.Z,0)::(.W,1)::(.O,0)::(.W,2*c)::T,(.W,0)::(.O,1)::(.W,9)::[]⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.Z,0)::(.W,1)::(.O,0)::(.W,2*c)::T,(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4) ⟨.mCL,(.W,1)::(.O,0)::(.W,2*c)::T,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,(.O,2)::(.W,0)::(.O,0)::(.W,2*c)::T,(.O,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6) ⟨.mFL,(.O,2)::(.W,0)::(.O,0)::(.W,2*c)::T,(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H5 (by core_step)
  have H7 : MacroAt (n+7) ⟨.mBR,(.O,3)::(.W,2*c)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H6 (by core_step)
  have H8 : MacroAt (n+8) ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,2*c)::T,(.O,0)::(.Z,0)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H7 (by core_step)
  have H9 : MacroAt (n+9) ⟨.mFL,(.O,0)::(.W,0)::(.O,1)::(.W,2*c)::T,(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H8 (by core_step)
  have H10 : MacroAt (n+10) ⟨.mBR,(.O,4)::(.W,2*c)::T,(.O,0)::(.Z,1)::(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H9 (by core_step)
  have H11 : MacroAt (n+11) ⟨.mBR,(.O,1)::(.W,0)::(.O,2)::(.W,2*c)::T,(.W,2*a+4)::(.O,1)::(.W,9)::[]⟩ := .next H10 (by core_step)
  have H12 : MacroAt (n+12) ⟨.mCL,(.O,1)::(.W,0)::(.O,2)::(.W,2*c)::T,(.O,2)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := .next H11 (by core_step)
  have H13 : MacroAt (n+13) ⟨.mEL,(.W,0)::(.O,2)::(.W,2*c)::T,(.W,0)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := .next H12 (by core_step)
  exact .next H13 (by core_step)

#print axioms h452NormalizeEmptyFinalL14

end
section
private theorem h452NormalizeEmptyThroughTwoTalls {n : Nat} (a b c : Nat)
    (T : List (TokL × Nat))
    (H : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+5)::(.Z,1)::(.W,2*b+1)::(.Z,1)::(.W,2*c+1)::T,[]⟩) :
    MacroAt (n+169) ⟨.mBR,(.O,1)::(.W,2*a+3)::(.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::T,
      (.W,10)::[]⟩ := by
  have P := h452NormalizeEmptyL50 a b c T H
  have Q := h452NormalizeFCore (2*a+3) 1 []
    ((.O,0)::(.W,2*b)::(.Z,1)::(.W,2*c+1)::T) (by change 1%2=1; decide) P
  have R := h452NormalizeEmptyL13BeforeTall a b c T Q
  have S := h452NormalizeFCore (2*a+2) 5 []
    ((.Z,0)::(.W,2*b+1)::(.O,0)::(.W,2*c)::T) (by change 5%2=1; decide) R
  exact S

/-- After either of the first two full reversals, resume the
tall/short sweep. Exactly four leading even left widths participate;
all deeper left tokens are unchanged. -/
theorem bH452NormalizeEmptyThroughRestart {n : Nat} (a b c d : Nat)
    (T : List (TokL × Nat))
    (H : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+5)::(.Z,1)::(.W,2*b+3)::
      (.Z,1)::(.W,2*c+1)::(.Z,1)::(.W,2*d+1)::T,[]⟩) :
    MacroAt (n+331)
      ⟨.mBR,(.O,2)::(.W,2*b+2)::(.Z,0)::(.W,2*c+1)::(.O,0)::(.W,2*d)::T,
        oddRelayFeed [2*a+1,17]⟩ := by
  have K := h452NormalizeEmptyThroughTwoTalls a (b+1) c ((.Z,1)::(.W,2*d+1)::T) H
  have L := h452NormalizeEmptyL18 a b c d T (by
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] using K)
  have Budget : ClockBudget 2 [2*a+3,9] := by simp [ClockBudget,Nat.add_mod] <;> omega
  have M := h452NormalizeTurnShortCore (2*b+1) (2*a+3) [9]
    ((.O,0)::(.W,2*c)::(.Z,1)::(.W,2*d+1)::T) Budget L
  have E : clockSweep 2 [2*a+3,9]=[2*a+1,17] := by simp [clockSweep] <;> omega
  rw [E] at M
  have N := h452NormalizeEmptyL13AfterShort a b c d T M
  exact N
#print axioms bH452NormalizeEmptyThroughRestart

/-- After the third reversal the second left width is W2.
Its different, shorter connector reaches the normalized donor. -/
theorem bH452NormalizeEmptyThroughDonor {n : Nat} (a c : Nat)
    (T : List (TokL × Nat))
    (H : MacroAt n ⟨.mAR,(.O,0)::(.Z,0)::(.W,2*a+5)::(.Z,1)::(.W,1)::(.Z,1)::(.W,2*c+1)::T,[]⟩) :
    MacroAt (n+183) ⟨.mEL,(.O,2)::(.W,2*c)::T,(.W,1)::(.O,1)::(.W,2*a+3)::(.O,1)::(.W,9)::[]⟩ := by
  have K := h452NormalizeEmptyThroughTwoTalls a 0 c T H
  exact h452NormalizeEmptyFinalL14 a c T K
#print axioms bH452NormalizeEmptyThroughDonor
end
section
private theorem h452NormalizeTurnOddAfterDebit (k : Nat) (R : List Nat)
    (K : 2≤k) (E : k%2=0) (B : ClockBudget (k+2) R) :
    ∀ w∈clockSweep k R, w%2=1 ∧ 3≤w := by
  induction R generalizing k with
  | nil => simp [clockSweep]
  | cons h R ih =>
    cases R with
    | nil =>
      change h%2=1 at B
      simp only [clockSweep,List.mem_singleton]
      intro w H
      rcases H with rfl
      exact ⟨by omega,by omega⟩
    | cons h' R =>
      obtain ⟨A,M,B⟩ := B
      simp only [clockSweep,List.mem_cons]
      intro w H
      rcases H with rfl | F
      · exact ⟨by omega,by omega⟩
      · exact ih (4*k) (by omega) (by omega)
          (clockBudgetMono (by omega : 4*k+2≤4*(k+2)) _ B) w F

/-- Run the homogeneous sweep up to its last cell, handle the last
left width W2 without requiring another input word, and complete
the common top connector and reversal. The hypotheses constrain
the guard reserve at the terminal cell. -/
theorem bH452NormalizeSweepThroughEmpty {n : Nat}
    (X : H452Normalize33Tape) (W : List Nat) (a b p : Nat)
    (G : h452Normalize33Guards X W)
    (D : let Y := h452Normalize33Result X W
      Y.a=p+30 ∧ Y.b=b+8 ∧ Y.c=a+1 ∧ Y.d=0 ∧ 1≤p ∧ 121≤Y.p ∧
        ClockBudget 1016 Y.R ∧ Y.R≠[])
    (H : MacroAt n (h452Normalize33Frame X W [(.O,1)])) :
    let Y := h452Normalize33Result X W
    let V := (2*p+1)::clockSweep 240 ((2*Y.p+1)::clockSweep 48 Y.R)
    ∃ t, t+W.length+72*4^X.R.length=72*4^(X.R.length+W.length) ∧
      MacroAt (n+t+(coreCount Y.R.length+shortCount (Y.R.length+1)+31)+
        (1080*4^(Y.R.length+1)+14)+7*(Y.R.length+3))
        ⟨.mAR,(.O,0)::(.Z,0)::NormalizeTurn.h452PostBandTurnStack
          ((b::V.map (fun v => (v-3)/2)).reverse)
          [(.W,2*a+1),(.Z,1),(.W,1),(.O,1)],[]⟩ := by
  let Y := h452Normalize33Result X W
  let U := (2*Y.p+1)::clockSweep 48 Y.R
  obtain ⟨A,B,C,DD,HP,HY,HR,NY⟩ := D
  change Y.a=p+30 at A
  change Y.b=b+8 at B
  change Y.c=a+1 at C
  change Y.d=0 at DD
  change 121≤Y.p at HY
  obtain ⟨t,Eq,J⟩ := bH452NormalizeTallShortSweep X W [(.O,1)] G H
  have K := bH452NormalizeTallShort33 Y.a Y.b Y.c Y.d Y.p Y.R [(.O,1)] NY
    (clockBudgetMono (by decide : 48≤1016) _ HR) J
  have KU : ClockBudget 960 (clockSweep 48 Y.R) := clockBudgetSweep 48 960 Y.R
    (by decide) (clockBudgetMono (by decide : 1008≤1016) _ HR)
  have SU : ClockBudget 968 (clockSweep 48 Y.R) := clockBudgetSweep 48 968 Y.R (by decide) HR
  have NU : clockSweep 48 Y.R≠[] := by
    intro E
    have L := clockSweep_length 48 Y.R
    rw [E] at L
    exact NY (List.length_eq_zero_iff.mp L.symm)
  have U242 : ClockBudget 242 U := by
    dsimp [U]
    cases E : clockSweep 48 Y.R with
    | nil => exact (NU E).elim
    | cons h R => exact ⟨by omega,by omega,E ▸ SU⟩
  have Odd : ∀ v∈(2*p+1)::clockSweep 240 U, v%2=1 ∧ 3≤v := by
    intro v M
    rcases List.mem_cons.mp M with rfl | M
    · exact ⟨by omega,by omega⟩
    · exact h452NormalizeTurnOddAfterDebit 240 U (by decide) (by decide) U242 v M
  have A' : 2*Y.a+1=2*p+61 := by omega
  have B' : 2*Y.b+2=2*b+18 := by omega
  have C' : 2*Y.c+3=2*a+5 := by omega
  have D' : 2*Y.d=0 := by omega
  have Turn := bH452NormalizeEndOfSweepThroughTurn b a p U (by simp [U])
    (clockBudgetMono (by decide : 240≤242) _ U242) Odd (by
      simpa only [A',B',C',D',U,Nat.add_assoc] using K)
  simp only [U,List.length_cons,clockSweep_length] at Turn
  refine ⟨t,Eq,?_⟩
  simpa only [Nat.add_assoc,Nat.reduceAdd] using Turn
#print axioms bH452NormalizeSweepThroughEmpty
end
