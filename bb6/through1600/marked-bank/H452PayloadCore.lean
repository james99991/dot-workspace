import H452PayloadLiteral
namespace BB6.H452
section

local infixl:65 " +ₗ " => List.zipWith Nat.add

private theorem zipAddLen (a b : List Nat) (L : a.length=b.length) :
    (a +ₗ b).length=a.length := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => simp at L
    | cons y b =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at L
      simp [ih _ L]

/-- Every paying rail of a core clock can be augmented independently by
any nonnegative even amount. The same rail increment passes through
the sweep, including the final rail (which gains the nominal debit). -/
theorem clockTransportEvenOffsets (k : Nat) (a b : List Nat)
    (L : a.length=b.length) (E : ∀ x ∈ b, x%2=0) (B : ClockBudget k a) :
    ClockBudget k (a +ₗ b) ∧
    clockSweep k (a +ₗ b)=(clockSweep k a) +ₗ b := by
  induction a generalizing k b with
  | nil => exact False.elim B
  | cons x a ih =>
    cases b with
    | nil => simp at L
    | cons v b =>
      have V := E v (by simp)
      have T : ∀ x ∈ b, x%2=0 := fun x hx => E x (by simp [hx])
      have L' : a.length=b.length := by simpa using L
      cases a with
      | nil =>
        cases b with
        | nil =>
          have X : x%2=1 := B
          change (x+v)%2=1 ∧ [x+v+k]=[x+k+v]
          exact ⟨by omega, by congr 1 <;> omega⟩
        | cons z b => simp at L'
      | cons y a =>
        cases b with
        | nil => simp at L'
        | cons z b =>
          have X : x%2=1 ∧ k+1≤x ∧ ClockBudget (4*k) (y::a) := B
          obtain ⟨P,Q⟩ := ih (4*k) (z::b) L' T X.2.2
          constructor
          · change (x+v)%2=1 ∧ k+1≤x+v ∧
                ClockBudget (4*k) ((y::a) +ₗ (z::b))
            exact ⟨by omega,by omega,P⟩
          · change (x+v-k)::clockSweep (4*k) ((y::a) +ₗ (z::b)) =
                (x-k+v)::((clockSweep (4*k) (y::a)) +ₗ (z::b))
            rw [Q]
            congr 1
            omega

/-- The signed difference between two paying vectors is preserved
coordinatewise, even when some rails are decreased. The cross-sum
form avoids truncating a negative difference in Nat. -/
theorem clockTransportSignedDifferences (k : Nat) (a b : List Nat)
    (L : a.length=b.length) (A : ClockBudget k a) (B : ClockBudget k b) :
    (clockSweep k a) +ₗ b = (clockSweep k b) +ₗ a := by
  induction a generalizing k b with
  | nil => exact False.elim A
  | cons x a ih =>
    cases b with
    | nil => simp at L
    | cons v b =>
      have L' : a.length=b.length := by simpa using L
      cases a with
      | nil =>
        cases b with
        | nil =>
          change [x+k+v]=[v+k+x]
          congr 1 <;> omega
        | cons z b => simp at L'
      | cons y a =>
        cases b with
        | nil => simp at L'
        | cons z b =>
          have Ha : x%2=1 ∧ k+1≤x ∧ ClockBudget (4*k) (y::a) := A
          have Hb : v%2=1 ∧ k+1≤v ∧ ClockBudget (4*k) (z::b) := B
          change (x-k+v)::((clockSweep (4*k) (y::a)) +ₗ (z::b)) =
            (v-k+x)::((clockSweep (4*k) (z::b)) +ₗ (y::a))
          rw [ih (4*k) (z::b) L' Ha.2.2 Hb.2.2]
          congr 1
          omega

/-- A common exact core sweep on an enlarged rail vector keeps the
same macro duration. Only the counts read from the right packet change.
The starting configuration must still be actually reachable. -/
theorem bTallCoreEvenRailTransport {n : Nat} (a : Nat) (V D : List Nat)
    (T : List (TokL × Nat)) (L : V.length=D.length)
    (E : ∀ x ∈ D, x%2=0) (B : ClockBudget 4 V)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::T,oddRelayFeed (V +ₗ D)⟩) :
    ∃ c S, clockSweep 4 (V +ₗ D)=c::S ∧
      clockSweep 4 (V +ₗ D)=((clockSweep 4 V) +ₗ D) ∧
      MacroAt (n+coreCount (V.length-1))
        ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,c+1)::corePack S⟩ ∧
      CoreShield T n (coreCount (V.length-1)) ∧ CoreNoEThree n (coreCount (V.length-1)) := by
  obtain ⟨P,Q⟩ := clockTransportEvenOffsets 4 V D L E B
  cases J : V +ₗ D with
  | nil =>
    rw [J] at P
    exact False.elim P
  | cons b R =>
    rw [J] at P H
    obtain ⟨c,S,Out,plan⟩ := corePlanOfBudget b R P
    have Len : R.length=V.length-1 := by
      have A := zipAddLen V D L
      rw [J] at A
      simp only [List.length_cons] at A
      omega
    refine ⟨c,S,Out,?_,?_⟩
    · simpa only [J] using Q
    · rw [←Len]
      exact plan.runWithNoEThree a n T H

/-- A common exact short-core sweep on an enlarged rail vector keeps the
same macro duration. Only the counts read from the right packet change.
The starting configuration must still be actually reachable. -/
theorem bShortCoreEvenRailTransport {n : Nat} (a : Nat) (V D : List Nat)
    (T : List (TokL × Nat)) (L : V.length=D.length)
    (E : ∀ x ∈ D, x%2=0) (B : ClockBudget 2 V)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::T,oddRelayFeed (V +ₗ D)⟩) :
    ∃ c S, clockSweep 2 (V +ₗ D)=c::S ∧
      clockSweep 2 (V +ₗ D)=((clockSweep 2 V) +ₗ D) ∧
      MacroAt (n+shortCount (V.length-1))
        ⟨.mBR,(.O,1)::(.W,a+1)::T,(.W,c+1)::corePack S⟩ ∧
      CoreShield T n (shortCount (V.length-1)) ∧ CoreNoEThree n (shortCount (V.length-1)) := by
  obtain ⟨P,Q⟩ := clockTransportEvenOffsets 2 V D L E B
  cases J : V +ₗ D with
  | nil =>
    rw [J] at P
    exact False.elim P
  | cons b R =>
    rw [J] at P H
    obtain ⟨c,S,Out,plan⟩ := shortCorePlanOfBudget b R P
    have Len : R.length=V.length-1 := by
      have A := zipAddLen V D L
      rw [J] at A
      simp only [List.length_cons] at A
      omega
    refine ⟨c,S,Out,?_,?_⟩
    · simpa only [J] using Q
    · rw [←Len]
      exact plan.run a n T H

#print axioms clockTransportEvenOffsets
#print axioms clockTransportSignedDifferences
#print axioms bShortCoreEvenRailTransport
#print axioms bTallCoreEvenRailTransport
end

/-- The guarded lower sweep has an exact endpoint; symbolic even
surpluses are added independently to every returned right width. -/
theorem h452TallCorePayloadExact {n : Nat}
    (a b c u : Nat) (R S D : List Nat) (L : List (TokL × Nat))
    (Len : R.length=D.length) (E0 : u%2=0) (E : ∀ v∈D,v%2=0)
    (B : ClockBudget 4 (b::R)) (Base : clockSweep 4 (b::R)=c::S)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,a+2)::L,
      oddRelayFeed ((b+u)::List.zipWith Nat.add R D)⟩) :
    MacroAt (n+coreCount R.length)
      ⟨.mBR,(.O,1)::(.W,a+1)::L,(.W,c+u+1)::corePack (List.zipWith Nat.add S D)⟩ := by
  have P : ∀ v∈u::D,v%2=0 := by
    intro v H
    rcases List.mem_cons.mp H with rfl|V
    · exact E0
    · exact E v V
  obtain ⟨d,U,Read,Sweep,At,_,_⟩ := bTallCoreEvenRailTransport a (b::R) (u::D) L
    (by simpa only [List.length_cons] using congrArg (·+1) Len) P B H
  rw [Base,Read] at Sweep
  obtain ⟨rfl,rfl⟩ := List.cons.inj Sweep
  have Len' : (b::R).length-1=R.length := by simp
  rw [Len'] at At
  exact At

theorem h452ShortCorePayloadExact {n : Nat}
    (a b c u : Nat) (R S D : List Nat) (L : List (TokL × Nat))
    (Len : R.length=D.length) (E0 : u%2=0) (E : ∀ v∈D,v%2=0)
    (B : ClockBudget 2 (b::R)) (Base : clockSweep 2 (b::R)=c::S)
    (H : MacroAt n ⟨.mBR,(.O,2)::(.W,0)::(.Z,0)::(.W,a)::L,
      oddRelayFeed ((b+u)::List.zipWith Nat.add R D)⟩) :
    MacroAt (n+shortCount R.length)
      ⟨.mBR,(.O,1)::(.W,a+1)::L,(.W,c+u+1)::corePack (List.zipWith Nat.add S D)⟩ := by
  have P : ∀ v∈u::D,v%2=0 := by
    intro v H
    rcases List.mem_cons.mp H with rfl|V
    · exact E0
    · exact E v V
  obtain ⟨d,U,Read,Sweep,At,_,_⟩ := bShortCoreEvenRailTransport a (b::R) (u::D) L
    (by simpa only [List.length_cons] using congrArg (·+1) Len) P B H
  rw [Base,Read] at Sweep
  obtain ⟨rfl,rfl⟩ := List.cons.inj Sweep
  have Len' : (b::R).length-1=R.length := by simp
  rw [Len'] at At
  exact At

#print axioms h452TallCorePayloadExact
#print axioms h452ShortCorePayloadExact
end BB6.H452
