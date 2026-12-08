section
/-- Budget at one interior marked rail separates exactly from
the budgets of all other rails. -/
theorem dTwoMarkedBudget (k v : Nat) (A R : List Nat) (N : R≠[]) :
    ClockBudget k (A++v::R) ↔
      dTwoFloorDepositBudget k A ∧ v%2=1 ∧ k*4^A.length+1≤v ∧
        ClockBudget (4*(k*4^A.length)) R := by
  rw [dTwoFloorBudgetPrefix k A (v::R) (by simp)]
  cases R with
  | nil => exact (N rfl).elim
  | cons h U => rfl

theorem dTwoMarkedSweep (k v : Nat) (A R : List Nat) (N : R≠[]) :
    clockSweep k (A++v::R) = dTwoFloorDepositSweep k A ++
      (v-k*4^A.length)::clockSweep (4*(k*4^A.length)) R := by
  rw [dTwoFloorSweepPrefix k A (v::R) (by simp)]
  cases R with
  | nil => exact (N rfl).elim
  | cons h U => rfl

/-- A paid virtual tall core transports a changed interior rail
without changing the exact macro time or any unmarked output rail. -/
theorem bH452TallTransportMarked {n : Nat} (a v u : Nat) (A R : List Nat)
    (N : R≠[]) (V : ClockBudget 4 (A++v::R))
    (O : u%2=1) (B : 4*4^A.length+1≤u) (T : List (TokL × Nat))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (A++u::R)⟩) :
    MacroAt (n+coreCount (A.length+R.length))
      ⟨.mBR,(.O,1)::(.W,a+1)::T,
        dTwoBuriedCoreOutput (dTwoFloorDepositSweep 4 A ++
          (u-4*4^A.length)::clockSweep (4*(4*4^A.length)) R)⟩ := by
  obtain ⟨D,_,_,U⟩ := (dTwoMarkedBudget 4 v A R N).1 V
  have B' := (dTwoMarkedBudget 4 u A R N).2 ⟨D,O,B,U⟩
  have S := dTwoMarkedSweep 4 u A R N
  cases A with
  | nil =>
    have K := bBuriedFloorTallCore a u R T B' H
    simp only [List.nil_append] at S
    rw [S] at K
    simpa using K
  | cons c A =>
    have K := bBuriedFloorTallCore a c (A++u::R) T B' H
    rw [←List.cons_append,S] at K
    simpa only [List.length_cons,List.length_append,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using K

/-- The matching short transport has half the marked charge. -/
theorem bH452ShortTransportMarked {n : Nat} (a v u : Nat) (A R : List Nat)
    (N : R≠[]) (V : ClockBudget 2 (A++v::R))
    (O : u%2=1) (B : 2*4^A.length+1≤u) (T : List (TokL × Nat))
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,oddRelayFeed (A++u::R)⟩) :
    MacroAt (n+shortCount (A.length+R.length))
      ⟨.mBR,(.O,1)::(.W,a+1)::T,
        dTwoBuriedCoreOutput (dTwoFloorDepositSweep 2 A ++
          (u-2*4^A.length)::clockSweep (4*(2*4^A.length)) R)⟩ := by
  obtain ⟨D,_,_,U⟩ := (dTwoMarkedBudget 2 v A R N).1 V
  have B' := (dTwoMarkedBudget 2 u A R N).2 ⟨D,O,B,U⟩
  have S := dTwoMarkedSweep 2 u A R N
  cases A with
  | nil =>
    have K := bBuriedFloorShortCore a u R T B' H
    simp only [List.nil_append] at S
    rw [S] at K
    simpa using K
  | cons c A =>
    have K := bBuriedFloorShortCore a c (A++u::R) T B' H
    rw [←List.cons_append,S] at K
    simpa only [List.length_cons,List.length_append,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using K

#print axioms dTwoMarkedBudget
#print axioms dTwoMarkedSweep
#print axioms bH452TallTransportMarked
#print axioms bH452ShortTransportMarked
end
section
/-- The measured later-buried cut separates the earlier maximum
marked-rail reserve from the first unpaid tall core. The arithmetic
also gives the exact residue required by the verified recovery.
It does not assert that the pre-cut operational schedule has been
proved for all j. Counts here are physical widths until storage. -/
theorem dTwoLaterBuriedCutInterval (j m : Nat)
    (E : 3*m+76250530=136*4^(j+14)) :
    45*4^(j+14)+4≤m ∧ m<46*4^(j+14)+2 ∧
      3*((m-45*4^(j+14)-1)+1)+76250530=4^(j+14) := by
  have K : 76250542≤4^(j+14) := Nat.le_trans
    (by decide +kernel : 76250542≤4^14)
    (Nat.pow_le_pow_right (by decide : 0<4) (by omega))
  omega

/-- Only the shifted rail's own bound is lost at the cut. For the
virtual-right budget of the recovery, use the same unmarked packet
and the exact minimum admissible replacement for the marked rail. -/
theorem dTwoLaterBuriedProxyAdmits (m : Nat) (A R : List Nat)
    (N : R≠[]) (H : ClockBudget 4 (A++m::R)) :
    ClockBudget 4 (A++(4*4^A.length+1)::R) :=
  clockBudgetReplaceMiddle 4 m (4*4^A.length+1) A R N H (by omega) (by omega)

#print axioms dTwoLaterBuriedCutInterval
#print axioms dTwoLaterBuriedProxyAdmits
end
