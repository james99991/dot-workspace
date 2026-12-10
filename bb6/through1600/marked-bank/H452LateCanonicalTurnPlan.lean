import H452LateCanonicalNarrow
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- The existing fold supplies the tail reserve. Retain the same
bound on its exposed head as well instead of projecting it away. -/
theorem h452Normalize33BankAfterLedger (q : Nat) (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[])
    (B : ClockBudget (h452Normalize33Reserve W.length+q*4^W.length) ((2*X.p+13)::X.R))
    (L : h452Normalize33LeftPaidTo q X.a X.b X.c X.d W) :
    let Y := h452Normalize33Result X W
    ClockBudget q ((2*Y.p+13)::Y.R) := by
  induction W generalizing X with
  | nil => simpa [h452Normalize33Reserve,h452Normalize33Result] using B
  | cons e W ih =>
    obtain ⟨A,_,_,Pay,Left⟩ := L
    let V := (2*X.p+13)::X.R
    let J := h452Normalize33Reserve W.length+q*4^W.length
    have B' : ClockBudget (12+4*J) V := by
      have E : h452Normalize33Reserve (e::W).length+q*4^(e::W).length=12+4*J := by
        dsimp only [J]
        simp only [List.length_cons,h452Normalize33Reserve,Nat.pow_succ]
        rw [show q*(4^W.length*4)=4*(q*4^W.length) by ac_rfl]
        omega
      change ClockBudget _ V at B
      rwa [E] at B
    have F : clockSweep 12 V=(2*X.p+1)::clockSweep 48 X.R := by
      cases E : X.R with
      | nil => exact (N E).elim
      | cons h R =>
        simp only [V,E,clockSweep,Nat.reduceMul,List.cons.injEq,and_true]
        omega
    have S := clockBudgetSweep 12 (4*J) V (by decide) B'
    rw [F] at S
    let Y := h452Normalize33Advance X e
    have NY : Y.R≠[] := by simp [Y,h452Normalize33Advance]
    have K : 2*(X.a-6)+13=2*X.a+1 := by omega
    have YB : ClockBudget J ((2*Y.p+13)::Y.R) := by
      change ClockBudget J ((2*(X.a-6)+13)::(2*X.p+1)::clockSweep 48 X.R)
      rw [K]
      exact ⟨by omega,by dsimp only [J]; omega,S⟩
    exact ih Y NY YB Left

private theorem lateTurnAfterNarrowBudget (p : Nat) (R : List Nat) (N : R≠[])
    (G : ClockBudget 252 ((2*p+13)::R)) :
    ClockBudget 48 R ∧ ClockBudget 240 ((2*p+1)::clockSweep 48 R) := by
  cases R with
  | nil => exact (N rfl).elim
  | cons h R =>
    have P : 253≤2*p+13 ∧ ClockBudget 1008 (h::R) := G.2
    have D := clockBudgetSweep 48 960 (h::R) (by decide) P.2
    refine ⟨clockBudgetMono (by decide : 48≤1008) _ P.2,?_⟩
    cases C : clockSweep 48 (h::R) with
    | nil =>
      have E := clockSweep_length 48 (h::R)
      rw [C] at E
      contradiction
    | cons h R => exact ⟨by omega,by have := P.1; omega,C ▸ D⟩

/-- A single initial and left-side ledger at 252 covers the ordinary
pass, its narrow last block, and all 108 dispatches of the turn. -/
theorem h452LateCanonicalSweepToTurn {n : Nat} (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[])
    (B : ClockBudget (h452Normalize33Reserve W.length+252*4^W.length) ((2*X.p+13)::X.R))
    (L : h452Normalize33LeftPaidTo 252 X.a X.b X.c X.d W)
    (H : MacroAt n (h452Normalize33Frame X W [(.O,1)]))
    (S : let Y := h452Normalize33Result X W; Y.d=0 ∧ 30≤Y.a ∧ 8≤Y.b ∧ 1≤Y.c) :
    let Y := h452Normalize33Result X W
    ∃ t, t+W.length+72*4^X.R.length=72*4^(X.R.length+W.length) ∧
      MacroAt (n+t+(216*4^Y.R.length-1)+(1080*4^(Y.R.length+1)+14))
        ⟨.mFL,[(.O,0),(.Z,2),(.W,2*(Y.c-1)+1),(.Z,1),(.W,1),(.O,1)],
          (.Z,0)::(.O,0)::(.W,2*(Y.b-8)+2)::corePack
            ((2*(Y.a-30)+1)::clockSweep 240 ((2*Y.p+1)::clockSweep 48 Y.R))⟩ := by
  let Y := h452Normalize33Result X W
  obtain ⟨ZD,A,KB,C⟩ : Y.d=0 ∧ 30≤Y.a ∧ 8≤Y.b ∧ 1≤Y.c := S
  obtain ⟨Ready,NY,_⟩ := h452Normalize33GuardsAndEndBudget 252 X W N B L
  have B' : ClockBudget 252 ((2*Y.p+13)::Y.R) := h452Normalize33BankAfterLedger 252 X W N B L
  obtain ⟨D48,D240⟩ := lateTurnAfterNarrowBudget Y.p Y.R NY B'
  obtain ⟨t,E,H1⟩ := bH452NormalizeTallShortSweep X W [(.O,1)] Ready H
  have H2 := h452LateCanonicalNarrow33 Y.a Y.b Y.c Y.p Y.R NY D48 (by
    simpa only [h452Normalize33Frame,List.foldr_nil,show (h452Normalize33Result X W).d=0 from ZD,
      Nat.reduceMul,Nat.reduceAdd] using H1)
  let R := (2*Y.p+1)::clockSweep 48 Y.R
  have U1 : 2*(Y.b-8)+18=2*Y.b+2 := by omega
  have U2 : 2*(Y.c-1)+5=2*Y.c+3 := by omega
  have U3 : 2*(Y.a-30)+61=2*Y.a+1 := by omega
  have H3 := bH452NormalizeEndOfSweepToTurn (Y.b-8) (Y.c-1) (Y.a-30) R
    (by simp [R]) D240 (by simpa only [U1,U2,U3,R] using H2)
  have RL : R.length=Y.R.length+1 := by simp [R,clockSweep_length]
  rw [RL] at H3
  exact ⟨t,E,H3⟩

#print axioms h452Normalize33BankAfterLedger
#print axioms h452LateCanonicalSweepToTurn
end BB6.H452
