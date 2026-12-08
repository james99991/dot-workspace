import H452NextGapLiteral
namespace BB6.H452
private def h452NormalizeFCoreOutput : List Nat → List (TokR × Nat)
  | [] => []
  | c::R => (.W,c+1)::corePack R

private theorem h452NormalizeFCore {n : Nat} (a p : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (B : ClockBudget 4 (p::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (p::R)⟩) :
    MacroAt (n+coreCount R.length)
      ⟨.mBR,(.O,1)::(.W,a+1)::T,h452NormalizeFCoreOutput (clockSweep 4 (p::R))⟩ := by
  obtain ⟨z,S,E,P⟩ := corePlanOfBudget p R B
  rw [E]
  exact (P.runWithNoEThree a n T H).1

private theorem h452NormalizeTurnShortCore {n : Nat} (a p : Nat) (R : List Nat)
    (T : List (TokL × Nat)) (B : ClockBudget 2 (p::R))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,oddRelayFeed (p::R)⟩) :
    MacroAt (n+shortCount R.length)
      ⟨.mBR,(.O,1)::(.W,a+1)::T,h452NormalizeFCoreOutput (clockSweep 2 (p::R))⟩ := by
  obtain ⟨z,S,E,P⟩ := shortCorePlanOfBudget p R B
  rw [E]
  exact (P.run a n T H).1

private theorem h452Normalize33SweepZero (R : List Nat) : clockSweep 0 R=R := by
  induction R with
  | nil => rfl
  | cons h R ih => cases R <;> simp [clockSweep,ih]

section
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192 in
set_option maxHeartbeats 42000000 in
theorem bH452NormalizeElevenEndThroughTallShort {n : Nat} (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 : Nat) (T : List (TokL × Nat)) (R : List Nat) (NR : R≠[]) (B : ClockBudget 3074958752 R)
    (H0 : MacroAt n ⟨.mBR,(.O,0)::(.W,2*v0+192184922)::(.Z,0)::(.W,2*v1+48046232)::(.Z,0)::(.W,2*v2+12011559)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*v17+768739690)::corePack R⟩) :
    MacroAt (n+(13837314384*4^R.length+57)) ⟨.mBR,(.O,2)::(.W,2*v14+2)::(.Z,0)::(.W,2*v15+1)::(.O,0)::(.W,2*v16)::T,(.O,0)::(.Z,0)::(.O,0)::(.W,2*v13+1)::(.O,1)::(.W,2*v12+1)::(.O,1)::(.W,2*v11+1)::(.O,1)::(.W,2*v10+1)::(.O,1)::(.W,2*v9+1)::(.O,1)::(.W,2*v8+1)::(.O,1)::(.W,2*v7+1)::(.O,1)::(.W,2*v6+1)::(.O,1)::(.W,2*v5+1)::(.O,1)::(.W,2*v4+1)::(.O,1)::(.W,2*v3+1)::(.O,1)::(.W,2*v2+1)::(.O,1)::(.W,2*v1+1)::(.O,1)::(.W,2*v0+1)::(.O,1)::(.W,2*v17+1)::corePack (clockSweep 3074958752 R)⟩ := by
  let X := fun k => clockSweep k R
  have N (k : Nat) : X k≠[] := by
    intro E
    have L := clockSweep_length k R
    change (X k).length=R.length at L
    rw [E] at L
    exact NR (List.length_eq_zero_iff.mp L.symm)
  have Len (k : Nat) : (X k).length=R.length := clockSweep_length k R
  have Paid (s k : Nat) (K : s+k≤3074958752) (Even : s%2=0) : ClockBudget k (X s) :=
    clockBudgetSweep s k R Even (clockBudgetMono K R B)
  have Hbase : MacroAt n ⟨.mBR,(.O,0)::(.W,2*v0+192184922)::(.Z,0)::(.W,2*v1+48046232)::(.Z,0)::(.W,2*v2+12011559)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.O,0)::(.Z,0)::(.O,0)::(.Z,0)::(.W,2*v17+768739690)::corePack (X 0)⟩ := by simpa [X,h452Normalize33SweepZero] using H0
  have L0 := bH452NormalizeElevenGapLiteral0 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.O,1)::(.W,0)::(.Z,0)::(.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) (corePack (X 0)) Hbase
  have B0 : ClockBudget 2 ((2*v0+192184923)::(2*v17+768739689)::X 0) := by
    have P := Paid 0 32 (by decide) (by decide)
    cases E : X 0 with
    | nil => exact (N 0 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,E ▸ P⟩
  have E0 : clockSweep 2 ((2*v0+192184923)::(2*v17+768739689)::X 0)=(2*v0+192184921)::(2*v17+768739681)::X 32 := by
    cases E : X 0 with
    | nil => exact (N 0 E).elim
    | cons h S =>
      have K : clockSweep 2 ((2*v0+192184923)::(2*v17+768739689)::h::S)=(2*v0+192184921)::(2*v17+768739681)::clockSweep 32 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 0=clockSweep 0 R from rfl,clockSweep_add]
  have K0 := h452NormalizeTurnShortCore (2*v1+48046230) (2*v0+192184923) ((2*v17+768739689)::X 0) ((.Z,0)::(.W,2*v2+12011559)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B0 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L0)
  rw [E0] at K0
  have H0 : MacroAt (n+22+shortCount (R.length+1)) ⟨.mBR,(.O,1)::(.W,2*v1+48046231)::(.Z,0)::(.W,2*v2+12011559)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v0+192184922)::(.O,1)::(.W,2*v17+768739681)::corePack (X 32)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K0
  have L1 := bH452NormalizeElevenGapLiteral1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.Z,0)::(.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) (corePack (X 32)) H0
  have B1 : ClockBudget 2 ((2*v1+48046231)::(2*v0+192184921)::(2*v17+768739681)::X 32) := by
    have P := Paid 32 128 (by decide) (by decide)
    cases E : X 32 with
    | nil => exact (N 32 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E1 : clockSweep 2 ((2*v1+48046231)::(2*v0+192184921)::(2*v17+768739681)::X 32)=(2*v1+48046229)::(2*v0+192184913)::(2*v17+768739649)::X 160 := by
    cases E : X 32 with
    | nil => exact (N 32 E).elim
    | cons h S =>
      have K : clockSweep 2 ((2*v1+48046231)::(2*v0+192184921)::(2*v17+768739681)::h::S)=(2*v1+48046229)::(2*v0+192184913)::(2*v17+768739649)::clockSweep 128 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 32=clockSweep 32 R from rfl,clockSweep_add]
  have K1 := h452NormalizeTurnShortCore (2*v2+12011557) (2*v1+48046231) ((2*v0+192184921)::(2*v17+768739681)::X 32) ((.O,1)::(.W,0)::(.Z,0)::(.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B1 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L1)
  rw [E1] at K1
  have H1 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)) ⟨.mBR,(.O,1)::(.W,2*v2+12011558)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v1+48046230)::(.O,1)::(.W,2*v0+192184913)::(.O,1)::(.W,2*v17+768739649)::corePack (X 160)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K1
  have L2 := bH452NormalizeElevenGapLiteral2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) ((.O,1)::(.W,2*v17+768739649)::corePack (X 160)) H1
  have B2 : ClockBudget 4 ((2*v1+48046229)::(2*v0+192184913)::(2*v17+768739649)::X 160) := by
    have P := Paid 160 256 (by decide) (by decide)
    cases E : X 160 with
    | nil => exact (N 160 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E2 : clockSweep 4 ((2*v1+48046229)::(2*v0+192184913)::(2*v17+768739649)::X 160)=(2*v1+48046225)::(2*v0+192184897)::(2*v17+768739585)::X 416 := by
    cases E : X 160 with
    | nil => exact (N 160 E).elim
    | cons h S =>
      have K : clockSweep 4 ((2*v1+48046229)::(2*v0+192184913)::(2*v17+768739649)::h::S)=(2*v1+48046225)::(2*v0+192184897)::(2*v17+768739585)::clockSweep 256 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 160=clockSweep 160 R from rfl,clockSweep_add]
  have K2 := h452NormalizeFCore (2*v2+12011556) (2*v1+48046229) ((2*v0+192184913)::(2*v17+768739649)::X 160) ((.Z,0)::(.W,0)::(.Z,0)::(.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B2 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L2)
  rw [E2] at K2
  have H2 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)) ⟨.mBR,(.O,1)::(.W,2*v2+12011557)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v3+3002889)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v1+48046226)::(.O,1)::(.W,2*v0+192184897)::(.O,1)::(.W,2*v17+768739585)::corePack (X 416)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K2
  have L3 := bH452NormalizeElevenGapLiteral3 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) ((.O,1)::(.W,2*v17+768739585)::corePack (X 416)) H2
  have B3 : ClockBudget 4 ((2*v2+12011557)::(2*v1+48046225)::(2*v0+192184897)::(2*v17+768739585)::X 416) := by
    have P := Paid 416 1024 (by decide) (by decide)
    cases E : X 416 with
    | nil => exact (N 416 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E3 : clockSweep 4 ((2*v2+12011557)::(2*v1+48046225)::(2*v0+192184897)::(2*v17+768739585)::X 416)=(2*v2+12011553)::(2*v1+48046209)::(2*v0+192184833)::(2*v17+768739329)::X 1440 := by
    cases E : X 416 with
    | nil => exact (N 416 E).elim
    | cons h S =>
      have K : clockSweep 4 ((2*v2+12011557)::(2*v1+48046225)::(2*v0+192184897)::(2*v17+768739585)::h::S)=(2*v2+12011553)::(2*v1+48046209)::(2*v0+192184833)::(2*v17+768739329)::clockSweep 1024 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 416=clockSweep 416 R from rfl,clockSweep_add]
  have K3 := h452NormalizeFCore (2*v3+3002888) (2*v2+12011557) ((2*v1+48046225)::(2*v0+192184897)::(2*v17+768739585)::X 416) ((.Z,0)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B3 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L3)
  rw [E3] at K3
  have H3 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)+18+coreCount (R.length+3)) ⟨.mBR,(.O,1)::(.W,2*v3+3002889)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v4+750722)::(.Z,0)::(.W,2*v5+187682)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v2+12011554)::(.O,1)::(.W,2*v1+48046209)::(.O,1)::(.W,2*v0+192184833)::(.O,1)::(.W,2*v17+768739329)::corePack (X 1440)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K3
  have L4 := bH452NormalizeElevenGapLiteral4 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) ((.O,1)::(.W,2*v0+192184833)::(.O,1)::(.W,2*v17+768739329)::corePack (X 1440)) H3
  have B4 : ClockBudget 2 ((2*v4+750723)::(2*v3+3002889)::(2*v2+12011553)::(2*v1+48046209)::(2*v0+192184833)::(2*v17+768739329)::X 1440) := by
    have P := Paid 1440 8192 (by decide) (by decide)
    cases E : X 1440 with
    | nil => exact (N 1440 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E4 : clockSweep 2 ((2*v4+750723)::(2*v3+3002889)::(2*v2+12011553)::(2*v1+48046209)::(2*v0+192184833)::(2*v17+768739329)::X 1440)=(2*v4+750721)::(2*v3+3002881)::(2*v2+12011521)::(2*v1+48046081)::(2*v0+192184321)::(2*v17+768737281)::X 9632 := by
    cases E : X 1440 with
    | nil => exact (N 1440 E).elim
    | cons h S =>
      have K : clockSweep 2 ((2*v4+750723)::(2*v3+3002889)::(2*v2+12011553)::(2*v1+48046209)::(2*v0+192184833)::(2*v17+768739329)::h::S)=(2*v4+750721)::(2*v3+3002881)::(2*v2+12011521)::(2*v1+48046081)::(2*v0+192184321)::(2*v17+768737281)::clockSweep 8192 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 1440=clockSweep 1440 R from rfl,clockSweep_add]
  have K4 := h452NormalizeTurnShortCore (2*v5+187680) (2*v4+750723) ((2*v3+3002889)::(2*v2+12011553)::(2*v1+48046209)::(2*v0+192184833)::(2*v17+768739329)::X 1440) ((.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B4 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L4)
  rw [E4] at K4
  have H4 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)+18+coreCount (R.length+3)+29+shortCount (R.length+5)) ⟨.mBR,(.O,1)::(.W,2*v5+187681)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v6+46920)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v7+11730)::(.Z,0)::(.W,2*v8+2934)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v4+750722)::(.O,1)::(.W,2*v3+3002881)::(.O,1)::(.W,2*v2+12011521)::(.O,1)::(.W,2*v1+48046081)::(.O,1)::(.W,2*v0+192184321)::(.O,1)::(.W,2*v17+768737281)::corePack (X 9632)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K4
  have L5 := bH452NormalizeElevenGapLiteral5 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) ((.O,1)::(.W,2*v2+12011521)::(.O,1)::(.W,2*v1+48046081)::(.O,1)::(.W,2*v0+192184321)::(.O,1)::(.W,2*v17+768737281)::corePack (X 9632)) H4
  have B5 : ClockBudget 2 ((2*v7+11731)::(2*v6+46921)::(2*v5+187681)::(2*v4+750721)::(2*v3+3002881)::(2*v2+12011521)::(2*v1+48046081)::(2*v0+192184321)::(2*v17+768737281)::X 9632) := by
    have P := Paid 9632 524288 (by decide) (by decide)
    cases E : X 9632 with
    | nil => exact (N 9632 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E5 : clockSweep 2 ((2*v7+11731)::(2*v6+46921)::(2*v5+187681)::(2*v4+750721)::(2*v3+3002881)::(2*v2+12011521)::(2*v1+48046081)::(2*v0+192184321)::(2*v17+768737281)::X 9632)=(2*v7+11729)::(2*v6+46913)::(2*v5+187649)::(2*v4+750593)::(2*v3+3002369)::(2*v2+12009473)::(2*v1+48037889)::(2*v0+192151553)::(2*v17+768606209)::X 533920 := by
    cases E : X 9632 with
    | nil => exact (N 9632 E).elim
    | cons h S =>
      have K : clockSweep 2 ((2*v7+11731)::(2*v6+46921)::(2*v5+187681)::(2*v4+750721)::(2*v3+3002881)::(2*v2+12011521)::(2*v1+48046081)::(2*v0+192184321)::(2*v17+768737281)::h::S)=(2*v7+11729)::(2*v6+46913)::(2*v5+187649)::(2*v4+750593)::(2*v3+3002369)::(2*v2+12009473)::(2*v1+48037889)::(2*v0+192151553)::(2*v17+768606209)::clockSweep 524288 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 9632=clockSweep 9632 R from rfl,clockSweep_add]
  have K5 := h452NormalizeTurnShortCore (2*v8+2932) (2*v7+11731) ((2*v6+46921)::(2*v5+187681)::(2*v4+750721)::(2*v3+3002881)::(2*v2+12011521)::(2*v1+48046081)::(2*v0+192184321)::(2*v17+768737281)::X 9632) ((.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B5 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L5)
  rw [E5] at K5
  have H5 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)+18+coreCount (R.length+3)+29+shortCount (R.length+5)+40+shortCount (R.length+8)) ⟨.mBR,(.O,1)::(.W,2*v8+2933)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v9+733)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v7+11730)::(.O,1)::(.W,2*v6+46913)::(.O,1)::(.W,2*v5+187649)::(.O,1)::(.W,2*v4+750593)::(.O,1)::(.W,2*v3+3002369)::(.O,1)::(.W,2*v2+12009473)::(.O,1)::(.W,2*v1+48037889)::(.O,1)::(.W,2*v0+192151553)::(.O,1)::(.W,2*v17+768606209)::corePack (X 533920)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K5
  have L6 := bH452NormalizeElevenGapLiteral6 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) ((.O,1)::(.W,2*v5+187649)::(.O,1)::(.W,2*v4+750593)::(.O,1)::(.W,2*v3+3002369)::(.O,1)::(.W,2*v2+12009473)::(.O,1)::(.W,2*v1+48037889)::(.O,1)::(.W,2*v0+192151553)::(.O,1)::(.W,2*v17+768606209)::corePack (X 533920)) H5
  have B6 : ClockBudget 4 ((2*v8+2933)::(2*v7+11729)::(2*v6+46913)::(2*v5+187649)::(2*v4+750593)::(2*v3+3002369)::(2*v2+12009473)::(2*v1+48037889)::(2*v0+192151553)::(2*v17+768606209)::X 533920) := by
    have P := Paid 533920 4194304 (by decide) (by decide)
    cases E : X 533920 with
    | nil => exact (N 533920 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E6 : clockSweep 4 ((2*v8+2933)::(2*v7+11729)::(2*v6+46913)::(2*v5+187649)::(2*v4+750593)::(2*v3+3002369)::(2*v2+12009473)::(2*v1+48037889)::(2*v0+192151553)::(2*v17+768606209)::X 533920)=(2*v8+2929)::(2*v7+11713)::(2*v6+46849)::(2*v5+187393)::(2*v4+749569)::(2*v3+2998273)::(2*v2+11993089)::(2*v1+47972353)::(2*v0+191889409)::(2*v17+767557633)::X 4728224 := by
    cases E : X 533920 with
    | nil => exact (N 533920 E).elim
    | cons h S =>
      have K : clockSweep 4 ((2*v8+2933)::(2*v7+11729)::(2*v6+46913)::(2*v5+187649)::(2*v4+750593)::(2*v3+3002369)::(2*v2+12009473)::(2*v1+48037889)::(2*v0+192151553)::(2*v17+768606209)::h::S)=(2*v8+2929)::(2*v7+11713)::(2*v6+46849)::(2*v5+187393)::(2*v4+749569)::(2*v3+2998273)::(2*v2+11993089)::(2*v1+47972353)::(2*v0+191889409)::(2*v17+767557633)::clockSweep 4194304 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 533920=clockSweep 533920 R from rfl,clockSweep_add]
  have K6 := h452NormalizeFCore (2*v9+732) (2*v8+2933) ((2*v7+11729)::(2*v6+46913)::(2*v5+187649)::(2*v4+750593)::(2*v3+3002369)::(2*v2+12009473)::(2*v1+48037889)::(2*v0+192151553)::(2*v17+768606209)::X 533920) ((.Z,0)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B6 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L6)
  rw [E6] at K6
  have H6 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)+18+coreCount (R.length+3)+29+shortCount (R.length+5)+40+shortCount (R.length+8)+18+coreCount (R.length+9)) ⟨.mBR,(.O,1)::(.W,2*v9+733)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v10+183)::(.O,1)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v8+2930)::(.O,1)::(.W,2*v7+11713)::(.O,1)::(.W,2*v6+46849)::(.O,1)::(.W,2*v5+187393)::(.O,1)::(.W,2*v4+749569)::(.O,1)::(.W,2*v3+2998273)::(.O,1)::(.W,2*v2+11993089)::(.O,1)::(.W,2*v1+47972353)::(.O,1)::(.W,2*v0+191889409)::(.O,1)::(.W,2*v17+767557633)::corePack (X 4728224)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K6
  have L7 := bH452NormalizeElevenGapLiteral7 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) ((.O,1)::(.W,2*v6+46849)::(.O,1)::(.W,2*v5+187393)::(.O,1)::(.W,2*v4+749569)::(.O,1)::(.W,2*v3+2998273)::(.O,1)::(.W,2*v2+11993089)::(.O,1)::(.W,2*v1+47972353)::(.O,1)::(.W,2*v0+191889409)::(.O,1)::(.W,2*v17+767557633)::corePack (X 4728224)) H6
  have B7 : ClockBudget 4 ((2*v9+733)::(2*v8+2929)::(2*v7+11713)::(2*v6+46849)::(2*v5+187393)::(2*v4+749569)::(2*v3+2998273)::(2*v2+11993089)::(2*v1+47972353)::(2*v0+191889409)::(2*v17+767557633)::X 4728224) := by
    have P := Paid 4728224 16777216 (by decide) (by decide)
    cases E : X 4728224 with
    | nil => exact (N 4728224 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E7 : clockSweep 4 ((2*v9+733)::(2*v8+2929)::(2*v7+11713)::(2*v6+46849)::(2*v5+187393)::(2*v4+749569)::(2*v3+2998273)::(2*v2+11993089)::(2*v1+47972353)::(2*v0+191889409)::(2*v17+767557633)::X 4728224)=(2*v9+729)::(2*v8+2913)::(2*v7+11649)::(2*v6+46593)::(2*v5+186369)::(2*v4+745473)::(2*v3+2981889)::(2*v2+11927553)::(2*v1+47710209)::(2*v0+190840833)::(2*v17+763363329)::X 21505440 := by
    cases E : X 4728224 with
    | nil => exact (N 4728224 E).elim
    | cons h S =>
      have K : clockSweep 4 ((2*v9+733)::(2*v8+2929)::(2*v7+11713)::(2*v6+46849)::(2*v5+187393)::(2*v4+749569)::(2*v3+2998273)::(2*v2+11993089)::(2*v1+47972353)::(2*v0+191889409)::(2*v17+767557633)::h::S)=(2*v9+729)::(2*v8+2913)::(2*v7+11649)::(2*v6+46593)::(2*v5+186369)::(2*v4+745473)::(2*v3+2981889)::(2*v2+11927553)::(2*v1+47710209)::(2*v0+190840833)::(2*v17+763363329)::clockSweep 16777216 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 4728224=clockSweep 4728224 R from rfl,clockSweep_add]
  have K7 := h452NormalizeFCore (2*v10+182) (2*v9+733) ((2*v8+2929)::(2*v7+11713)::(2*v6+46849)::(2*v5+187393)::(2*v4+749569)::(2*v3+2998273)::(2*v2+11993089)::(2*v1+47972353)::(2*v0+191889409)::(2*v17+767557633)::X 4728224) ((.Z,0)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B7 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L7)
  rw [E7] at K7
  have H7 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)+18+coreCount (R.length+3)+29+shortCount (R.length+5)+40+shortCount (R.length+8)+18+coreCount (R.length+9)+18+coreCount (R.length+10)) ⟨.mBR,(.O,1)::(.W,2*v10+183)::(.Z,0)::(.W,2*v11+47)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v9+730)::(.O,1)::(.W,2*v8+2913)::(.O,1)::(.W,2*v7+11649)::(.O,1)::(.W,2*v6+46593)::(.O,1)::(.W,2*v5+186369)::(.O,1)::(.W,2*v4+745473)::(.O,1)::(.W,2*v3+2981889)::(.O,1)::(.W,2*v2+11927553)::(.O,1)::(.W,2*v1+47710209)::(.O,1)::(.W,2*v0+190840833)::(.O,1)::(.W,2*v17+763363329)::corePack (X 21505440)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K7
  have L8 := bH452NormalizeElevenGapLiteral8 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) ((.O,1)::(.W,2*v7+11649)::(.O,1)::(.W,2*v6+46593)::(.O,1)::(.W,2*v5+186369)::(.O,1)::(.W,2*v4+745473)::(.O,1)::(.W,2*v3+2981889)::(.O,1)::(.W,2*v2+11927553)::(.O,1)::(.W,2*v1+47710209)::(.O,1)::(.W,2*v0+190840833)::(.O,1)::(.W,2*v17+763363329)::corePack (X 21505440)) H7
  have B8 : ClockBudget 2 ((2*v10+183)::(2*v9+729)::(2*v8+2913)::(2*v7+11649)::(2*v6+46593)::(2*v5+186369)::(2*v4+745473)::(2*v3+2981889)::(2*v2+11927553)::(2*v1+47710209)::(2*v0+190840833)::(2*v17+763363329)::X 21505440) := by
    have P := Paid 21505440 33554432 (by decide) (by decide)
    cases E : X 21505440 with
    | nil => exact (N 21505440 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E8 : clockSweep 2 ((2*v10+183)::(2*v9+729)::(2*v8+2913)::(2*v7+11649)::(2*v6+46593)::(2*v5+186369)::(2*v4+745473)::(2*v3+2981889)::(2*v2+11927553)::(2*v1+47710209)::(2*v0+190840833)::(2*v17+763363329)::X 21505440)=(2*v10+181)::(2*v9+721)::(2*v8+2881)::(2*v7+11521)::(2*v6+46081)::(2*v5+184321)::(2*v4+737281)::(2*v3+2949121)::(2*v2+11796481)::(2*v1+47185921)::(2*v0+188743681)::(2*v17+754974721)::X 55059872 := by
    cases E : X 21505440 with
    | nil => exact (N 21505440 E).elim
    | cons h S =>
      have K : clockSweep 2 ((2*v10+183)::(2*v9+729)::(2*v8+2913)::(2*v7+11649)::(2*v6+46593)::(2*v5+186369)::(2*v4+745473)::(2*v3+2981889)::(2*v2+11927553)::(2*v1+47710209)::(2*v0+190840833)::(2*v17+763363329)::h::S)=(2*v10+181)::(2*v9+721)::(2*v8+2881)::(2*v7+11521)::(2*v6+46081)::(2*v5+184321)::(2*v4+737281)::(2*v3+2949121)::(2*v2+11796481)::(2*v1+47185921)::(2*v0+188743681)::(2*v17+754974721)::clockSweep 33554432 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 21505440=clockSweep 21505440 R from rfl,clockSweep_add]
  have K8 := h452NormalizeTurnShortCore (2*v11+45) (2*v10+183) ((2*v9+729)::(2*v8+2913)::(2*v7+11649)::(2*v6+46593)::(2*v5+186369)::(2*v4+745473)::(2*v3+2981889)::(2*v2+11927553)::(2*v1+47710209)::(2*v0+190840833)::(2*v17+763363329)::X 21505440) ((.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B8 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L8)
  rw [E8] at K8
  have H8 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)+18+coreCount (R.length+3)+29+shortCount (R.length+5)+40+shortCount (R.length+8)+18+coreCount (R.length+9)+18+coreCount (R.length+10)+18+shortCount (R.length+11)) ⟨.mBR,(.O,1)::(.W,2*v11+46)::(.O,1)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v10+182)::(.O,1)::(.W,2*v9+721)::(.O,1)::(.W,2*v8+2881)::(.O,1)::(.W,2*v7+11521)::(.O,1)::(.W,2*v6+46081)::(.O,1)::(.W,2*v5+184321)::(.O,1)::(.W,2*v4+737281)::(.O,1)::(.W,2*v3+2949121)::(.O,1)::(.W,2*v2+11796481)::(.O,1)::(.W,2*v1+47185921)::(.O,1)::(.W,2*v0+188743681)::(.O,1)::(.W,2*v17+754974721)::corePack (X 55059872)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K8
  have L9 := bH452NormalizeElevenGapLiteral9 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) ((.O,1)::(.W,2*v8+2881)::(.O,1)::(.W,2*v7+11521)::(.O,1)::(.W,2*v6+46081)::(.O,1)::(.W,2*v5+184321)::(.O,1)::(.W,2*v4+737281)::(.O,1)::(.W,2*v3+2949121)::(.O,1)::(.W,2*v2+11796481)::(.O,1)::(.W,2*v1+47185921)::(.O,1)::(.W,2*v0+188743681)::(.O,1)::(.W,2*v17+754974721)::corePack (X 55059872)) H8
  have B9 : ClockBudget 4 ((2*v10+181)::(2*v9+721)::(2*v8+2881)::(2*v7+11521)::(2*v6+46081)::(2*v5+184321)::(2*v4+737281)::(2*v3+2949121)::(2*v2+11796481)::(2*v1+47185921)::(2*v0+188743681)::(2*v17+754974721)::X 55059872) := by
    have P := Paid 55059872 67108864 (by decide) (by decide)
    cases E : X 55059872 with
    | nil => exact (N 55059872 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E9 : clockSweep 4 ((2*v10+181)::(2*v9+721)::(2*v8+2881)::(2*v7+11521)::(2*v6+46081)::(2*v5+184321)::(2*v4+737281)::(2*v3+2949121)::(2*v2+11796481)::(2*v1+47185921)::(2*v0+188743681)::(2*v17+754974721)::X 55059872)=(2*v10+177)::(2*v9+705)::(2*v8+2817)::(2*v7+11265)::(2*v6+45057)::(2*v5+180225)::(2*v4+720897)::(2*v3+2883585)::(2*v2+11534337)::(2*v1+46137345)::(2*v0+184549377)::(2*v17+738197505)::X 122168736 := by
    cases E : X 55059872 with
    | nil => exact (N 55059872 E).elim
    | cons h S =>
      have K : clockSweep 4 ((2*v10+181)::(2*v9+721)::(2*v8+2881)::(2*v7+11521)::(2*v6+46081)::(2*v5+184321)::(2*v4+737281)::(2*v3+2949121)::(2*v2+11796481)::(2*v1+47185921)::(2*v0+188743681)::(2*v17+754974721)::h::S)=(2*v10+177)::(2*v9+705)::(2*v8+2817)::(2*v7+11265)::(2*v6+45057)::(2*v5+180225)::(2*v4+720897)::(2*v3+2883585)::(2*v2+11534337)::(2*v1+46137345)::(2*v0+184549377)::(2*v17+738197505)::clockSweep 67108864 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 55059872=clockSweep 55059872 R from rfl,clockSweep_add]
  have K9 := h452NormalizeFCore (2*v11+44) (2*v10+181) ((2*v9+721)::(2*v8+2881)::(2*v7+11521)::(2*v6+46081)::(2*v5+184321)::(2*v4+737281)::(2*v3+2949121)::(2*v2+11796481)::(2*v1+47185921)::(2*v0+188743681)::(2*v17+754974721)::X 55059872) ((.Z,0)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B9 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L9)
  rw [E9] at K9
  have H9 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)+18+coreCount (R.length+3)+29+shortCount (R.length+5)+40+shortCount (R.length+8)+18+coreCount (R.length+9)+18+coreCount (R.length+10)+18+shortCount (R.length+11)+7+coreCount (R.length+11)) ⟨.mBR,(.O,1)::(.W,2*v11+45)::(.Z,0)::(.W,0)::(.Z,0)::(.W,2*v12+11)::(.O,1)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v10+178)::(.O,1)::(.W,2*v9+705)::(.O,1)::(.W,2*v8+2817)::(.O,1)::(.W,2*v7+11265)::(.O,1)::(.W,2*v6+45057)::(.O,1)::(.W,2*v5+180225)::(.O,1)::(.W,2*v4+720897)::(.O,1)::(.W,2*v3+2883585)::(.O,1)::(.W,2*v2+11534337)::(.O,1)::(.W,2*v1+46137345)::(.O,1)::(.W,2*v0+184549377)::(.O,1)::(.W,2*v17+738197505)::corePack (X 122168736)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K9
  have L10 := bH452NormalizeElevenGapLiteral10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) ((.O,1)::(.W,2*v8+2817)::(.O,1)::(.W,2*v7+11265)::(.O,1)::(.W,2*v6+45057)::(.O,1)::(.W,2*v5+180225)::(.O,1)::(.W,2*v4+720897)::(.O,1)::(.W,2*v3+2883585)::(.O,1)::(.W,2*v2+11534337)::(.O,1)::(.W,2*v1+46137345)::(.O,1)::(.W,2*v0+184549377)::(.O,1)::(.W,2*v17+738197505)::corePack (X 122168736)) H9
  have B10 : ClockBudget 4 ((2*v11+45)::(2*v10+177)::(2*v9+705)::(2*v8+2817)::(2*v7+11265)::(2*v6+45057)::(2*v5+180225)::(2*v4+720897)::(2*v3+2883585)::(2*v2+11534337)::(2*v1+46137345)::(2*v0+184549377)::(2*v17+738197505)::X 122168736) := by
    have P := Paid 122168736 268435456 (by decide) (by decide)
    cases E : X 122168736 with
    | nil => exact (N 122168736 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E10 : clockSweep 4 ((2*v11+45)::(2*v10+177)::(2*v9+705)::(2*v8+2817)::(2*v7+11265)::(2*v6+45057)::(2*v5+180225)::(2*v4+720897)::(2*v3+2883585)::(2*v2+11534337)::(2*v1+46137345)::(2*v0+184549377)::(2*v17+738197505)::X 122168736)=(2*v11+41)::(2*v10+161)::(2*v9+641)::(2*v8+2561)::(2*v7+10241)::(2*v6+40961)::(2*v5+163841)::(2*v4+655361)::(2*v3+2621441)::(2*v2+10485761)::(2*v1+41943041)::(2*v0+167772161)::(2*v17+671088641)::X 390604192 := by
    cases E : X 122168736 with
    | nil => exact (N 122168736 E).elim
    | cons h S =>
      have K : clockSweep 4 ((2*v11+45)::(2*v10+177)::(2*v9+705)::(2*v8+2817)::(2*v7+11265)::(2*v6+45057)::(2*v5+180225)::(2*v4+720897)::(2*v3+2883585)::(2*v2+11534337)::(2*v1+46137345)::(2*v0+184549377)::(2*v17+738197505)::h::S)=(2*v11+41)::(2*v10+161)::(2*v9+641)::(2*v8+2561)::(2*v7+10241)::(2*v6+40961)::(2*v5+163841)::(2*v4+655361)::(2*v3+2621441)::(2*v2+10485761)::(2*v1+41943041)::(2*v0+167772161)::(2*v17+671088641)::clockSweep 268435456 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 122168736=clockSweep 122168736 R from rfl,clockSweep_add]
  have K10 := h452NormalizeFCore (2*v12+10) (2*v11+45) ((2*v10+177)::(2*v9+705)::(2*v8+2817)::(2*v7+11265)::(2*v6+45057)::(2*v5+180225)::(2*v4+720897)::(2*v3+2883585)::(2*v2+11534337)::(2*v1+46137345)::(2*v0+184549377)::(2*v17+738197505)::X 122168736) ((.Z,0)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B10 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L10)
  rw [E10] at K10
  have H10 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)+18+coreCount (R.length+3)+29+shortCount (R.length+5)+40+shortCount (R.length+8)+18+coreCount (R.length+9)+18+coreCount (R.length+10)+18+shortCount (R.length+11)+7+coreCount (R.length+11)+18+coreCount (R.length+12)) ⟨.mBR,(.O,1)::(.W,2*v12+11)::(.Z,0)::(.W,2*v13+4)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v11+42)::(.O,1)::(.W,2*v10+161)::(.O,1)::(.W,2*v9+641)::(.O,1)::(.W,2*v8+2561)::(.O,1)::(.W,2*v7+10241)::(.O,1)::(.W,2*v6+40961)::(.O,1)::(.W,2*v5+163841)::(.O,1)::(.W,2*v4+655361)::(.O,1)::(.W,2*v3+2621441)::(.O,1)::(.W,2*v2+10485761)::(.O,1)::(.W,2*v1+41943041)::(.O,1)::(.W,2*v0+167772161)::(.O,1)::(.W,2*v17+671088641)::corePack (X 390604192)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K10
  have L11 := bH452NormalizeElevenGapLiteral11 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) ((.O,1)::(.W,2*v9+641)::(.O,1)::(.W,2*v8+2561)::(.O,1)::(.W,2*v7+10241)::(.O,1)::(.W,2*v6+40961)::(.O,1)::(.W,2*v5+163841)::(.O,1)::(.W,2*v4+655361)::(.O,1)::(.W,2*v3+2621441)::(.O,1)::(.W,2*v2+10485761)::(.O,1)::(.W,2*v1+41943041)::(.O,1)::(.W,2*v0+167772161)::(.O,1)::(.W,2*v17+671088641)::corePack (X 390604192)) H10
  have B11 : ClockBudget 2 ((2*v12+11)::(2*v11+41)::(2*v10+161)::(2*v9+641)::(2*v8+2561)::(2*v7+10241)::(2*v6+40961)::(2*v5+163841)::(2*v4+655361)::(2*v3+2621441)::(2*v2+10485761)::(2*v1+41943041)::(2*v0+167772161)::(2*v17+671088641)::X 390604192) := by
    have P := Paid 390604192 536870912 (by decide) (by decide)
    cases E : X 390604192 with
    | nil => exact (N 390604192 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E11 : clockSweep 2 ((2*v12+11)::(2*v11+41)::(2*v10+161)::(2*v9+641)::(2*v8+2561)::(2*v7+10241)::(2*v6+40961)::(2*v5+163841)::(2*v4+655361)::(2*v3+2621441)::(2*v2+10485761)::(2*v1+41943041)::(2*v0+167772161)::(2*v17+671088641)::X 390604192)=(2*v12+9)::(2*v11+33)::(2*v10+129)::(2*v9+513)::(2*v8+2049)::(2*v7+8193)::(2*v6+32769)::(2*v5+131073)::(2*v4+524289)::(2*v3+2097153)::(2*v2+8388609)::(2*v1+33554433)::(2*v0+134217729)::(2*v17+536870913)::X 927475104 := by
    cases E : X 390604192 with
    | nil => exact (N 390604192 E).elim
    | cons h S =>
      have K : clockSweep 2 ((2*v12+11)::(2*v11+41)::(2*v10+161)::(2*v9+641)::(2*v8+2561)::(2*v7+10241)::(2*v6+40961)::(2*v5+163841)::(2*v4+655361)::(2*v3+2621441)::(2*v2+10485761)::(2*v1+41943041)::(2*v0+167772161)::(2*v17+671088641)::h::S)=(2*v12+9)::(2*v11+33)::(2*v10+129)::(2*v9+513)::(2*v8+2049)::(2*v7+8193)::(2*v6+32769)::(2*v5+131073)::(2*v4+524289)::(2*v3+2097153)::(2*v2+8388609)::(2*v1+33554433)::(2*v0+134217729)::(2*v17+536870913)::clockSweep 536870912 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 390604192=clockSweep 390604192 R from rfl,clockSweep_add]
  have K11 := h452NormalizeTurnShortCore (2*v13+2) (2*v12+11) ((2*v11+41)::(2*v10+161)::(2*v9+641)::(2*v8+2561)::(2*v7+10241)::(2*v6+40961)::(2*v5+163841)::(2*v4+655361)::(2*v3+2621441)::(2*v2+10485761)::(2*v1+41943041)::(2*v0+167772161)::(2*v17+671088641)::X 390604192) ((.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B11 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L11)
  rw [E11] at K11
  have H11 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)+18+coreCount (R.length+3)+29+shortCount (R.length+5)+40+shortCount (R.length+8)+18+coreCount (R.length+9)+18+coreCount (R.length+10)+18+shortCount (R.length+11)+7+coreCount (R.length+11)+18+coreCount (R.length+12)+18+shortCount (R.length+13)) ⟨.mBR,(.O,1)::(.W,2*v13+3)::(.Z,0)::(.W,2*v14+3)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v12+10)::(.O,1)::(.W,2*v11+33)::(.O,1)::(.W,2*v10+129)::(.O,1)::(.W,2*v9+513)::(.O,1)::(.W,2*v8+2049)::(.O,1)::(.W,2*v7+8193)::(.O,1)::(.W,2*v6+32769)::(.O,1)::(.W,2*v5+131073)::(.O,1)::(.W,2*v4+524289)::(.O,1)::(.W,2*v3+2097153)::(.O,1)::(.W,2*v2+8388609)::(.O,1)::(.W,2*v1+33554433)::(.O,1)::(.W,2*v0+134217729)::(.O,1)::(.W,2*v17+536870913)::corePack (X 927475104)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K11
  have L12 := bH452NormalizeElevenGapLiteral12 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 ((.Z,1)::(.W,2*v16+1)::T) ((.O,1)::(.W,2*v10+129)::(.O,1)::(.W,2*v9+513)::(.O,1)::(.W,2*v8+2049)::(.O,1)::(.W,2*v7+8193)::(.O,1)::(.W,2*v6+32769)::(.O,1)::(.W,2*v5+131073)::(.O,1)::(.W,2*v4+524289)::(.O,1)::(.W,2*v3+2097153)::(.O,1)::(.W,2*v2+8388609)::(.O,1)::(.W,2*v1+33554433)::(.O,1)::(.W,2*v0+134217729)::(.O,1)::(.W,2*v17+536870913)::corePack (X 927475104)) H11
  have B12 : ClockBudget 2 ((2*v13+3)::(2*v12+9)::(2*v11+33)::(2*v10+129)::(2*v9+513)::(2*v8+2049)::(2*v7+8193)::(2*v6+32769)::(2*v5+131073)::(2*v4+524289)::(2*v3+2097153)::(2*v2+8388609)::(2*v1+33554433)::(2*v0+134217729)::(2*v17+536870913)::X 927475104) := by
    have P := Paid 927475104 2147483648 (by decide) (by decide)
    cases E : X 927475104 with
    | nil => exact (N 927475104 E).elim
    | cons h S =>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,E ▸ P⟩
  have E12 : clockSweep 2 ((2*v13+3)::(2*v12+9)::(2*v11+33)::(2*v10+129)::(2*v9+513)::(2*v8+2049)::(2*v7+8193)::(2*v6+32769)::(2*v5+131073)::(2*v4+524289)::(2*v3+2097153)::(2*v2+8388609)::(2*v1+33554433)::(2*v0+134217729)::(2*v17+536870913)::X 927475104)=(2*v13+1)::(2*v12+1)::(2*v11+1)::(2*v10+1)::(2*v9+1)::(2*v8+1)::(2*v7+1)::(2*v6+1)::(2*v5+1)::(2*v4+1)::(2*v3+1)::(2*v2+1)::(2*v1+1)::(2*v0+1)::(2*v17+1)::X 3074958752 := by
    cases E : X 927475104 with
    | nil => exact (N 927475104 E).elim
    | cons h S =>
      have K : clockSweep 2 ((2*v13+3)::(2*v12+9)::(2*v11+33)::(2*v10+129)::(2*v9+513)::(2*v8+2049)::(2*v7+8193)::(2*v6+32769)::(2*v5+131073)::(2*v4+524289)::(2*v3+2097153)::(2*v2+8388609)::(2*v1+33554433)::(2*v0+134217729)::(2*v17+536870913)::h::S)=(2*v13+1)::(2*v12+1)::(2*v11+1)::(2*v10+1)::(2*v9+1)::(2*v8+1)::(2*v7+1)::(2*v6+1)::(2*v5+1)::(2*v4+1)::(2*v3+1)::(2*v2+1)::(2*v1+1)::(2*v0+1)::(2*v17+1)::clockSweep 2147483648 (h::S) := by
        simp only [clockSweep,Nat.reduceMul,Nat.reduceAdd,List.cons.injEq,and_true] <;> omega
      rw [K,←E,show X 927475104=clockSweep 927475104 R from rfl,clockSweep_add]
  have K12 := h452NormalizeTurnShortCore (2*v14+1) (2*v13+3) ((2*v12+9)::(2*v11+33)::(2*v10+129)::(2*v9+513)::(2*v8+2049)::(2*v7+8193)::(2*v6+32769)::(2*v5+131073)::(2*v4+524289)::(2*v3+2097153)::(2*v2+8388609)::(2*v1+33554433)::(2*v0+134217729)::(2*v17+536870913)::X 927475104) ((.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T) B12 (by simpa only [oddRelayFeed,corePack,Nat.add_assoc,Nat.reduceAdd] using L12)
  rw [E12] at K12
  have H12 : MacroAt (n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)+18+coreCount (R.length+3)+29+shortCount (R.length+5)+40+shortCount (R.length+8)+18+coreCount (R.length+9)+18+coreCount (R.length+10)+18+shortCount (R.length+11)+7+coreCount (R.length+11)+18+coreCount (R.length+12)+18+shortCount (R.length+13)+18+shortCount (R.length+14)) ⟨.mBR,(.O,1)::(.W,2*v14+2)::(.O,0)::(.W,2*v15)::(.Z,1)::(.W,2*v16+1)::T,(.W,2*v13+2)::(.O,1)::(.W,2*v12+1)::(.O,1)::(.W,2*v11+1)::(.O,1)::(.W,2*v10+1)::(.O,1)::(.W,2*v9+1)::(.O,1)::(.W,2*v8+1)::(.O,1)::(.W,2*v7+1)::(.O,1)::(.W,2*v6+1)::(.O,1)::(.W,2*v5+1)::(.O,1)::(.W,2*v4+1)::(.O,1)::(.W,2*v3+1)::(.O,1)::(.W,2*v2+1)::(.O,1)::(.W,2*v1+1)::(.O,1)::(.W,2*v0+1)::(.O,1)::(.W,2*v17+1)::corePack (X 3074958752)⟩ := by
    simpa only [h452NormalizeFCoreOutput,corePack,List.length_cons,Len,Nat.add_assoc,Nat.reduceAdd] using K12
  have L13 := bH452NormalizeElevenGapLiteral13 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 (T) ((.O,1)::(.W,2*v11+1)::(.O,1)::(.W,2*v10+1)::(.O,1)::(.W,2*v9+1)::(.O,1)::(.W,2*v8+1)::(.O,1)::(.W,2*v7+1)::(.O,1)::(.W,2*v6+1)::(.O,1)::(.W,2*v5+1)::(.O,1)::(.W,2*v4+1)::(.O,1)::(.W,2*v3+1)::(.O,1)::(.W,2*v2+1)::(.O,1)::(.W,2*v1+1)::(.O,1)::(.W,2*v0+1)::(.O,1)::(.W,2*v17+1)::corePack (X 3074958752)) H12
  have EQ : n+22+shortCount (R.length+1)+18+shortCount (R.length+2)+7+coreCount (R.length+2)+18+coreCount (R.length+3)+29+shortCount (R.length+5)+40+shortCount (R.length+8)+18+coreCount (R.length+9)+18+coreCount (R.length+10)+18+shortCount (R.length+11)+7+coreCount (R.length+11)+18+coreCount (R.length+12)+18+shortCount (R.length+13)+18+shortCount (R.length+14)+13=n+(13837314384*4^R.length+57) := by
    have C_shortCount_1 := shortCount_formula (R.length+1)
    simp only [Nat.pow_add,Nat.reducePow] at C_shortCount_1
    have C_shortCount_2 := shortCount_formula (R.length+2)
    simp only [Nat.pow_add,Nat.reducePow] at C_shortCount_2
    have C_coreCount_2 := coreCount_formula (R.length+2)
    simp only [Nat.pow_add,Nat.reducePow] at C_coreCount_2
    have C_coreCount_3 := coreCount_formula (R.length+3)
    simp only [Nat.pow_add,Nat.reducePow] at C_coreCount_3
    have C_shortCount_5 := shortCount_formula (R.length+5)
    simp only [Nat.pow_add,Nat.reducePow] at C_shortCount_5
    have C_shortCount_8 := shortCount_formula (R.length+8)
    simp only [Nat.pow_add,Nat.reducePow] at C_shortCount_8
    have C_coreCount_9 := coreCount_formula (R.length+9)
    simp only [Nat.pow_add,Nat.reducePow] at C_coreCount_9
    have C_coreCount_10 := coreCount_formula (R.length+10)
    simp only [Nat.pow_add,Nat.reducePow] at C_coreCount_10
    have C_shortCount_11 := shortCount_formula (R.length+11)
    simp only [Nat.pow_add,Nat.reducePow] at C_shortCount_11
    have C_coreCount_11 := coreCount_formula (R.length+11)
    simp only [Nat.pow_add,Nat.reducePow] at C_coreCount_11
    have C_coreCount_12 := coreCount_formula (R.length+12)
    simp only [Nat.pow_add,Nat.reducePow] at C_coreCount_12
    have C_shortCount_13 := shortCount_formula (R.length+13)
    simp only [Nat.pow_add,Nat.reducePow] at C_shortCount_13
    have C_shortCount_14 := shortCount_formula (R.length+14)
    simp only [Nat.pow_add,Nat.reducePow] at C_shortCount_14
    omega
  simpa only [EQ,X] using L13
#print axioms bH452NormalizeElevenEndThroughTallShort
end

end BB6.H452
