import H452TallClock
import H452AffineClockBudget

namespace BB6.H452

/-- Parity and cumulative budget of the heads retired by the cut. -/
def tallRetiredBudget : Nat → Nat → List Nat → Prop
  | 0,_,_ => True
  | _+1,_,[] => False
  | k+1,b,w::rs => w%2=1 ∧ b+1≤w ∧ tallRetiredBudget k (4*b) rs

private theorem tallRetiredMono (k a b : Nat) (rs : List Nat) (E : a≤b) :
    tallRetiredBudget k b rs → tallRetiredBudget k a rs := by
  induction k generalizing a b rs with
  | zero => intro; trivial
  | succ k ih =>
    cases rs with
    | nil => exact id
    | cons w rs =>
      rintro ⟨O,P,U⟩
      exact ⟨O,by omega,ih _ _ rs (by omega) U⟩

private theorem tallSplitBudget (k b : Nat) (rs : List Nat) (K : k<rs.length) :
    ClockBudget b rs ↔ tallRetiredBudget k b rs ∧ ClockBudget (4^k*b) (rs.drop k) := by
  induction k generalizing b rs with
  | zero => simp [tallRetiredBudget]
  | succ k ih =>
    cases rs with
    | nil => simp at K
    | cons w ts =>
      cases ts with
      | nil => simp at K
      | cons c R =>
        have K' : k<(c::R).length := by simp at K ⊢; omega
        have I := ih (4*b) (c::R) K'
        simp only [ClockBudget,tallRetiredBudget,List.drop_succ_cons,Nat.pow_succ,Nat.mul_assoc]
        rw [I]
        simp only [and_assoc]

private theorem tallBudgetMono (a b : Nat) (xs : List Nat) (E : a≤b) :
    ClockBudget b xs → ClockBudget a xs := fun H => clockBudgetMono E _ H

private theorem tallRetiredAfterSweep (k a b : Nat) (rs : List Nat)
    (K : k<rs.length) (E : a%2=0) (A : ClockBudget a rs) :
    tallRetiredBudget k b (clockSweep a rs) ↔ tallRetiredBudget k (a+b) rs := by
  induction k generalizing a b rs with
  | zero => simp [tallRetiredBudget]
  | succ k ih =>
    cases rs with
    | nil => simp at K
    | cons w ts =>
      cases ts with
      | nil => simp at K
      | cons c R =>
        have K' : k<(c::R).length := by simp at K ⊢; omega
        have I := ih (4*a) (4*b) (c::R) K' (by omega) A.2.2
        have P : (w-a)%2=1 := by have H := A.1; have H' := A.2.1; omega
        change ((w-a)%2=1 ∧ b+1≤w-a ∧ tallRetiredBudget k (4*b) (clockSweep (4*a) (c::R))) ↔
          (w%2=1 ∧ a+b+1≤w ∧ tallRetiredBudget k (4*(a+b)) (c::R))
        rw [I,Nat.mul_add]
        have W := A.1
        have W' := A.2.1
        constructor
        · rintro ⟨_,H,K⟩
          exact ⟨W,by omega,K⟩
        · rintro ⟨_,H,K⟩
          exact ⟨P,by omega,K⟩

private theorem tallClosedDrop (n a : Nat) (rs : List Nat) :
    (clockSweep a rs).drop n = clockSweep (4^n*a) (rs.drop n) := by
  induction n generalizing a rs with
  | zero => simp
  | succ n ih =>
    cases rs with
    | nil => rfl
    | cons w ts =>
      cases ts with
      | nil => simp [clockSweep]
      | cons c R =>
        simpa [clockSweep,Nat.pow_succ,Nat.mul_assoc] using ih (4*a) (c::R)

/-- A single-pass arithmetic test: retired heads have a geometric
prefix minimum, and the surviving rails have one geometrically
weighted budget on the unspent suffix. -/
def h452TallClosedGuard (k : Nat) (rs : List Nat) : Prop :=
  k<rs.length ∧ tallRetiredBudget k 4 rs ∧
    ClockBudget (4^(k+1)-4) (rs.drop k)

private theorem checkedBudgetIff (a : Nat) (rs : List Nat) :
    checkClockBudgetAged a rs=true ↔ ClockBudget a rs := by
  constructor
  · exact checkClockBudgetAgedSound _ _
  · intro H
    induction rs generalizing a with
    | nil => cases H
    | cons w ts ih =>
      cases ts with
      | nil => simpa [checkClockBudgetAged,ClockBudget] using H
      | cons c R =>
        obtain ⟨O,P,B⟩ := H
        simp [checkClockBudgetAged,O,P,ih (4*a) B]

private theorem nextFourthExists (p : TallCutEntry) :
    (∃ q, p.nextFourth=some q) ↔
      (5≤p.head ∧ p.head%2=1) ∧ ClockBudget 12 p.rails := by
  constructor
  · rintro ⟨q,H⟩
    unfold TallCutEntry.nextFourth at H
    by_cases C : p.checkFourth=true
    · simpa [TallCutEntry.checkFourth,checkedBudgetIff] using C
    · rw [ite_eq_right C] at H
      cases H
  · intro H
    have C : p.checkFourth=true := by
      simpa [TallCutEntry.checkFourth,checkedBudgetIff] using H
    unfold TallCutEntry.nextFourth
    rw [ite_eq_left C]
    cases S : clockSweep 12 p.rails with
    | nil =>
      have L := clockSweep_length 12 p.rails
      rw [S] at L
      have E : p.rails=[] := List.length_eq_zero_iff.mp L.symm
      rw [E] at H
      exact H.2.elim
    | cons c R => exact ⟨_,rfl⟩

private theorem tallNextWidths (p q : TallCutEntry) (H : p.nextFourth=some q) :
    q.head::q.rails=clockSweep 12 p.rails := by
  unfold TallCutEntry.nextFourth at H
  by_cases C : p.checkFourth=true
  · rw [ite_eq_left C] at H
    cases E : clockSweep 12 p.rails with
    | nil => simp [E] at H
    | cons c S =>
      rw [E] at H
      cases H
      rfl
  · rw [ite_eq_right C] at H
    cases H

private theorem tallClosedShift (k : Nat) (rs : List Nat) (A : ClockBudget 12 rs) :
    h452TallClosedGuard k (clockSweep 12 rs) ↔
      k<rs.length ∧ tallRetiredBudget k 16 rs ∧
        ClockBudget (4^(k+1+1)-4) (rs.drop k) := by
  unfold h452TallClosedGuard
  rw [clockSweep_length]
  by_cases K : k<rs.length
  · rw [tallRetiredAfterSweep k 12 4 rs K (by decide) A,tallClosedDrop]
    have B := ((tallSplitBudget k 12 rs K).mp A).2
    have E : (4^k*12)%2=0 := by omega
    rw [h452ClockBudgetSweepIffAdd _ _ _ E B]
    have P4 : 4^(k+1)=4^k*4 := by rw [Nat.pow_succ]
    have P16 : 4^(k+1+1)=4^k*16 := by rw [Nat.pow_succ,P4]; omega
    have P1 : 1≤4^k := Nat.one_le_pow _ _ (by decide)
    rw [show 4^k*12+(4^(k+1)-4)=4^(k+1+1)-4 by rw [P4,P16]; omega]
  · simp [K]

private theorem tallClosedStepPays (k h : Nat) (rs : List Nat)
    (H : h452TallClosedGuard (k+1) (h::rs)) :
    (5≤h ∧ h%2=1) ∧ ClockBudget 12 rs := by
  obtain ⟨K,⟨O,Pay,R⟩,B⟩ := H
  have K' : k<rs.length := by simpa using K
  refine ⟨⟨Pay,O⟩,(tallSplitBudget k 12 rs K').mpr ⟨tallRetiredMono _ 12 16 _ (by decide) R,?_⟩⟩
  have B' : ClockBudget (4^(k+1+1)-4) (rs.drop k) := B
  have P16 : 4^(k+1+1)=4^k*16 := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  have P1 : 1≤4^k := Nat.one_le_pow _ _ (by decide)
  exact tallBudgetMono _ _ _ (by rw [P16]; omega) B'

private theorem tallClosedStep (k h : Nat) (rs : List Nat) (A : ClockBudget 12 rs)
    (O : 5≤h ∧ h%2=1) :
    h452TallClosedGuard k (clockSweep 12 rs) ↔ h452TallClosedGuard (k+1) (h::rs) := by
  rw [tallClosedShift k rs A]
  simp [h452TallClosedGuard,tallRetiredBudget,O.1,O.2]

theorem h452TallFourthClosedGuardIff (k : Nat) (p : TallCutEntry) (K : 0<k) :
    (∃ q,h452TallFourthRun k p=some q) ↔ h452TallClosedGuard k (p.head::p.rails) := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa [h452TallFourthRun,h452TallClosedGuard,tallRetiredBudget, and_assoc,
        and_left_comm, and_comm, checkedBudgetIff] using
        (show (∃ q,p.nextFourth=some q) ↔ h452TallClosedGuard 1 (p.head::p.rails) by
          rw [nextFourthExists]
          unfold h452TallClosedGuard
          simp only [List.length_cons,List.drop_succ_cons,List.drop_zero,tallRetiredBudget,and_true]
          constructor
          · rintro ⟨⟨P,O⟩,B⟩
            have N : p.rails≠[] := by intro E; rw [E] at B; exact B.elim
            exact ⟨by cases E : p.rails <;> simp_all,⟨O,P⟩,B⟩
          · rintro ⟨_,⟨O,P⟩,B⟩
            exact ⟨⟨P,O⟩,B⟩)
    | succ k =>
      constructor
      · rintro ⟨q,H⟩
        cases E : p.nextFourth with
        | none => simp [h452TallFourthRun,E] at H
        | some r =>
          simp [h452TallFourthRun,E] at H
          have ⟨O,A⟩ := (nextFourthExists p).mp ⟨r,E⟩
          have G := (ih r (by omega)).mp ⟨q,H⟩
          rw [tallNextWidths p r E] at G
          exact (tallClosedStep _ _ _ A O).mp G
      · intro G
        have ⟨O,A⟩ := tallClosedStepPays _ _ _ G
        obtain ⟨r,E⟩ := (nextFourthExists p).mpr ⟨O,A⟩
        have G' := (tallClosedStep _ _ _ A O).mpr G
        rw [←tallNextWidths p r E] at G'
        obtain ⟨q,H⟩ := (ih r (by omega)).mpr G'
        exact ⟨q,by simpa [h452TallFourthRun,E] using H⟩

def tallRetiredCheck : Nat → Nat → List Nat → Bool
  | 0,_,_ => true
  | _+1,_,[] => false
  | k+1,b,w::rs => decide (w%2=1 ∧ b+1≤w) && tallRetiredCheck k (4*b) rs

private theorem tallRetiredCheckIff (k b : Nat) (rs : List Nat) :
    tallRetiredCheck k b rs=true ↔ tallRetiredBudget k b rs := by
  induction k generalizing b rs with
  | zero => simp [tallRetiredCheck,tallRetiredBudget]
  | succ k ih =>
    cases rs with
    | nil => simp [tallRetiredCheck,tallRetiredBudget]
    | cons w rs => simp [tallRetiredCheck,tallRetiredBudget,ih,and_assoc]

def h452TallClosedCheck (k : Nat) (rs : List Nat) : Bool :=
  decide (k<rs.length) && tallRetiredCheck k 4 rs &&
    checkClockBudgetAged (4^(k+1)-4) (rs.drop k)

theorem h452TallClosedCheckIff (k : Nat) (rs : List Nat) :
    h452TallClosedCheck k rs=true ↔ h452TallClosedGuard k rs := by
  simp [h452TallClosedCheck,h452TallClosedGuard,tallRetiredCheckIff,checkedBudgetIff,and_assoc]

/-- A successful single-pass check is enough to get a real machine
segment with the exact clock and right sweep, without evaluating the
original quadratic checker on concrete widths. -/
theorem h452TallClosedMachine (k : Nat) (p : TallCutEntry) (K : 0<k)
    (C : h452TallClosedCheck k (p.head::p.rails)=true)
    (H : MacroAt p.time p.config) :
    ∃ q : TallCutEntry, MacroAt q.time q.config ∧
      q.time=p.time+(72*(4^p.rails.length-4^(p.rails.length-k))-11*k) ∧
      q.head::q.rails=clockSweep (4^(k+1)-4) ((p.head::p.rails).drop k) := by
  obtain ⟨q,E⟩ := (h452TallFourthClosedGuardIff k p K).mpr ((h452TallClosedCheckIff k _).mp C)
  exact ⟨q,h452TallFourthRun_sound _ _ _ E H,h452TallFourthCheckedClock _ _ _ E,
    h452TallFourthCheckedRight _ _ _ E⟩

theorem h452TallFourthRunAppend (i j : Nat) (p : TallCutEntry) :
    h452TallFourthRun (i+j) p = (h452TallFourthRun i p).bind (h452TallFourthRun j) := by
  induction i generalizing p with
  | zero => simp [h452TallFourthRun]
  | succ i ih =>
    rw [Nat.succ_add]
    cases E : p.nextFourth <;> simp [h452TallFourthRun,E,ih]

#print axioms h452TallClosedMachine
#print axioms h452TallFourthRunAppend
#print axioms h452TallFourthClosedGuardIff
end BB6.H452
