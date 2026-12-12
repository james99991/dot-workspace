import H452TurnLadder

/- The prepared reversal obstruction survives the three known
sparse C clamps and the unbounded C blank-left clamp at **every**
primitive boundary, not just at the turns tested by the model. -/
namespace BB6.H452.TurnClamps
open BB6.H452.Backward
open BB6.H452.GatePreimage
open BB6.H452.DirectionalStar
open BB6.H452.MixedTiles
open BB6.H452.TurnLadder

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- A stronger, bounded sufficient test for the four C clamps. -/
def passes (s : WordCfg) : Bool :=
  if s.1=.C then
    if s.2.head then !read0 s.2.right 0 || !read0 s.2.right 1 || read0 s.2.left 0
    else !read0 s.2.left 0 || (read0 s.2.right 2 && read0 s.2.right 3)
  else true

def cleared (s : Cfg) : Prop :=
  ¬ patternHolds basinPattern s ∧ ¬ patternHolds zeroFourPattern s ∧
    ¬ patternHolds oneSixPattern s ∧ (s.mode=.C → ¬ Escape s)

theorem passesImpliesCleared {s : WordCfg} (H : passes s=true) : cleared (denote s) := by
  obtain ⟨q,x⟩ := s
  change cleared (literal q x)
  by_cases Q : q=.C
  · subst q
    cases B : x.head
    · have C : read0 x.left 0=false ∨ (read0 x.right 2=true ∧ read0 x.right 3=true) := by
        simpa [passes,B,Bool.or_eq_true,Bool.and_eq_true] using H
      refine ⟨?_,?_,?_,?_⟩
      · intro P
        rcases C with L|⟨U,_⟩
        · exact Bool.noConfusion (L.symm.trans (P.2 (Int.negSucc 0,true) (by decide)))
        · exact Bool.noConfusion (U.symm.trans (P.2 (3,false) (by decide)))
      · intro P
        rcases C with L|⟨_,U⟩
        · exact Bool.noConfusion (L.symm.trans (P.2 (Int.negSucc 0,true) (by decide)))
        · exact Bool.noConfusion (U.symm.trans (P.2 (4,false) (by decide)))
      · intro P
        rcases C with L|⟨U,_⟩
        · exact Bool.noConfusion (L.symm.trans (P.2 (Int.negSucc 0,true) (by decide)))
        · exact Bool.noConfusion (U.symm.trans (P.2 (3,false) (by decide)))
      · intro _ Ab
        have D : x.head=true := Ab.2.1
        exact Bool.noConfusion (B.symm.trans D)
    · have C : (read0 x.right 0=false ∨ read0 x.right 1=false) ∨ read0 x.left 0=true := by
        simpa [passes,B,Bool.or_eq_true] using H
      refine ⟨?_,?_,?_,?_⟩
      · intro P
        exact Bool.noConfusion (B.symm.trans (P.2 (0,false) (by decide)))
      · intro P
        exact Bool.noConfusion (B.symm.trans (P.2 (0,false) (by decide)))
      · intro P
        exact Bool.noConfusion (B.symm.trans (P.2 (0,false) (by decide)))
      · intro _ E
        rcases C with (D|D)|D
        · have X : read0 x.right 0=true := E.2.2.1
          exact Bool.noConfusion (D.symm.trans X)
        · have X : read0 x.right 1=true := E.2.2.2
          exact Bool.noConfusion (D.symm.trans X)
        · have X : read0 x.left 0=false := E.1 (Int.negSucc 0) (by decide)
          exact Bool.noConfusion (D.symm.trans X)
  · refine ⟨fun h => Q h.1,fun h => Q h.1,fun h => Q h.1,fun h => False.elim (Q h)⟩

def keeps : Nat → WordCfg → Bool
  | 0,s => passes s
  | n+1,s => passes s && ((wordStep s).elim false (keeps n))

theorem keepsAppend {n m : Nat} {s t : WordCfg}
    (T : wordTicks n s=some t) (H : keeps n s=true) (J : keeps m t=true) :
      keeps (n+m) s=true := by
  induction n generalizing s with
  | zero =>
    have E : s=t := Option.some.inj T
    subst s
    simpa using J
  | succ n ih =>
    cases E : wordStep s with
    | none => simp [wordTicks,E] at T
    | some u =>
      simp only [wordTicks,E,Option.bind_some] at T
      have K : passes s=true ∧ keeps n u=true := by
        simpa [keeps,E,Bool.and_eq_true] using H
      rw [Nat.succ_add]
      simpa [keeps,E,K.1] using ih T K.2

private theorem tilePasses (L R : List Bool) :
    keeps 15 (.D,leftEntry (tile++L) R)=true := by
  cases R with
  | nil => rfl
  | cons b R => cases b <;> rfl

private theorem capPasses (L R : List Bool) :
    keeps 6 (.D,leftEntry (cap++L) (marks++R))=true := rfl

private theorem finalPasses (L R : List Bool) :
    keeps 12 (.C,firstTurn L R)=true := by
  cases R with
  | nil => rfl
  | cons b R => cases b <;> rfl

private theorem tileExit (L R : List Bool) :
    wordTicks 15 (.D,leftEntry (tile++L) R)=some (.D,leftEntry L (marks++R)) :=
  rfl

private theorem initialExit (L R : List Bool) :
    wordTicks 12 (.C,firstTurn L R)=some (.D,leftEntry L (marks++R)) :=
  rfl

theorem repeatedTilesPass (n : Nat) (L R : List Bool) :
    keeps (15*n) (.D,leftEntry (copies tile n++L) R)=true := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [show 15*(n+1)=15+15*n by omega,copies,List.append_assoc]
    exact keepsAppend (tileExit (copies tile n++L) R)
      (tilePasses _ _) (ih (marks++R))

private theorem marksComm (n : Nat) (R : List Bool) :
    copies marks n++(marks++R)=marks++(copies marks n++R) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copies,List.append_assoc]; rw [ih]

theorem fromTurnKeepsClamps (n : Nat) (L R : List Bool) :
    keeps (12+(15*n+6)) (.C,firstTurn (copies tile n++(cap++L)) R)=true := by
  have E := tracedExit (15*n) (.D,leftEntry (copies tile n++(cap++L)) (marks++R))
  rw [repeatTrace] at E
  have E' : some ((.D,leftEntry (cap++L) (copies marks n++(marks++R))) : WordCfg) =
      wordTicks (15*n) (.D,leftEntry (copies tile n++(cap++L)) (marks++R)) := E
  have C : keeps 6 (.D,leftEntry (cap++L) (copies marks n++(marks++R)))=true := by
    rw [marksComm]; exact capPasses L (copies marks n++R)
  have Z := keepsAppend E'.symm (repeatedTilesPass n (cap++L) (marks++R)) C
  exact keepsAppend (initialExit _ R) (finalPasses _ _) Z

theorem keepsAt {k m : Nat} {s t : WordCfg}
    (B : m≤k) (H : keeps k s=true) (T : wordTicks m s=some t) :
    cleared (denote t) := by
  induction m generalizing k s with
  | zero =>
    have E : s=t := Option.some.inj T
    subst s
    apply passesImpliesCleared
    cases k with
    | zero => exact H
    | succ k => exact (Bool.and_eq_true_iff.mp H).1
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases E : wordStep s with
      | none => simp [wordTicks,E] at T
      | some z =>
        have K : keeps k z=true := by
          exact (Bool.and_eq_true_iff.mp (by simpa [keeps,E] using H :
            (passes s && keeps k z)=true)).2
        simp only [wordTicks,E,Option.bind_some] at T
        exact ih (by omega) K T

theorem everyPreparedTurnPrefixCleared (n m : Nat) (L R : List Bool)
    (B : m≤12+(15*n+6)) {t : WordCfg}
    (T : wordTicks m (.C,firstTurn (copies tile n++(cap++L)) R)=some t) :
    cleared (denote t) := keepsAt B (fromTurnKeepsClamps n L R) T

/-- Even after the known C no-origin clamps, arbitrarily many
direction segments can be required in the prepared domain. -/
theorem arbitraryClampedTurnObstruction (k : Nat) :
    ∃ s : WordCfg,
      TurnProvenance.BeforeTurn true s.1 s.2 ∧ ¬ StopsInSegments k s ∧
      ∃ (n : Nat) (dirs : List Bool) (t : WordCfg),
        traced n s=some (dirs,t) ∧ step (denote t)=none ∧
        ∀ m≤n, ∀ u, wordTicks m s=some u → cleared (denote u) := by
  let L : List Bool := []
  let R : List Bool := []
  let s : WordCfg := (.C,firstTurn (copies tile k++(cap++L)) R)
  refine ⟨s,firstTurnShape _ _,noBoundedSegmentStop k k (by omega) L R,
    12+(15*k+6),turnClock++(copies tileClock k++capClock),
    (.F,⟨false,L,[false,true,false,false]++(copies marks k++(marks++R))⟩),
    haltsFromActualTurnTrace k L R,rfl,?_⟩
  intro m M u U
  exact everyPreparedTurnPrefixCleared k m L R M U

#print axioms arbitraryClampedTurnObstruction
#print axioms passesImpliesCleared
#print axioms fromTurnKeepsClamps
#print axioms everyPreparedTurnPrefixCleared
end BB6.H452.TurnClamps
