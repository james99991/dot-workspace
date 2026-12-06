import Lean

/- Independent transcription of the F321 counter map. The original source
   bridge, not re-proved in this file, connects (1,1) to the literal machine. -/
namespace BB6.F321

def step (a d : Nat) : Option (Nat × Nat) :=
  if d + 2 ≤ a then some (a - d - 2, 2 * d + 3)
  else if a = d + 1 then none
  else if a = d then some (2 * a + 4, 1)
  else if 3 * a + 1 ≤ d then some (4 * a + 6, d - 3 * a)
  else some (4 * a + 6, if (d-a) % 2 = 0 then 2 else 1)

def run : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, s => some s
  | n+1, (a,d) => (step a d).bind (run n)

theorem none_iff (a d : Nat) : step a d = none ↔ a = d + 1 := by
  unfold step
  split
  · simp
    omega
  · split
    · simp_all
    · have h : ¬ a = d + 1 := by assumption
      simp only [h, iff_false]
      split
      · simp
      · split
        · simp
        · split <;> simp

/-- Only a High or Far predecessor can land on the stopping diagonal. -/
theorem gate_predecessor_iff (a d : Nat) :
    (∃ x y, step a d = some (x,y) ∧ x = y + 1) ↔
      a = 3*d+6 ∨ d = 7*a+5 := by
  unfold step
  split
  · rename_i h
    constructor
    · rintro ⟨x, y, he, hx⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      omega
    · rintro (ha | hd)
      · exact ⟨_, _, rfl, by omega⟩
      · omega
  · rename_i h
    split
    · simp_all
      omega
    · rename_i hs
      split
      · simp_all
        omega
      · rename_i he
        split
        · constructor
          · rintro ⟨x, y, hh, hx⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hh
            omega
          · rintro (ha | hd)
            · omega
            · exact ⟨_, _, rfl, by omega⟩
        · split <;> (simp_all; omega)

theorem blankPrefix : run 13 (1,1) = some (110,1) := by decide

#print axioms none_iff
#print axioms gate_predecessor_iff
#print axioms blankPrefix


/-- The unconditional affine High formula on signed integers. This is
a congruence abstraction, not a legal counter path past the High guard. -/
def ghostHigh : Nat → Int × Int
  | 0 => (6, 1)
  | n + 1 =>
    let (a, d) := ghostHigh n
    (a - d - 2, 2 * d + 3)

theorem ghostHighFormula (n : Nat) :
    ghostHigh n = (10 + (n : Int) - 4 * (2 : Int)^n, 4 * (2 : Int)^n - 3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ghostHigh, ih, Int.natCast_succ, Int.pow_succ]
    apply Prod.ext
    · change 10 + (n : Int) - 4 * (2 : Int)^n - (4 * 2^n - 3) - 2 =
        10 + ((n : Int) + 1) - 4 * (2^n * 2)
      omega
    · change 2 * (4 * (2 : Int)^n - 3) + 3 = 4 * (2^n * 2) - 3
      omega

/-- At every dyadic resolution the affine High orbit from the post-seed
state meets a terminal residue. The actual High block is much shorter. -/
theorem dyadicGhostGate (k : Nat) :
    ∃ h : Nat, ∃ q : Int,
      (ghostHigh h).1 - (ghostHigh h).2 - 1 = ((2 : Int)^k) * q := by
  let t : Nat := 2^k - 1
  let u : Nat := k+12
  let j : Nat := t*u
  let h : Nat := k+j
  have ht : t + 1 = 2^k := by
    have hp : (0 : Nat) < 2^k := Nat.pow_pos (by decide)
    dsimp [t]
    omega
  have hNat : h + 12 = 2^k * u := by
    rw [← ht, Nat.add_mul, Nat.one_mul]
    dsimp [h, j, u]
    omega
  have hi : (h : Int) + 12 = (2 : Int)^k * (u : Int) := by
    exact_mod_cast hNat
  refine ⟨h, (u : Int) - 8 * (2 : Int)^j, ?_⟩
  rw [ghostHighFormula]
  change 10 + (h : Int) - 4 * 2^h - (4 * 2^h - 3) - 1 = _
  have hh : (2 : Int)^h = 2^k * 2^j := by
    change (2 : Int)^(k+j) = _
    rw [Int.pow_add]
  have hm : (2 : Int)^k * (8 * 2^j) = 8 * (2^k * 2^j) := by ac_rfl
  rw [hh, Int.mul_sub, hm]
  generalize (2 : Int)^k * 2^j = P
  omega

#print axioms ghostHighFormula
#print axioms dyadicGhostGate


theorem stepSumGrows {a d x y : Nat} (h : step a d = some (x,y)) :
    a + d < x + y := by
  unfold step at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    omega
  · split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        omega
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          omega
        · split at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)

#print axioms stepSumGrows


theorem dyadicInductivePredicateMeetsDiagonal (k : Nat) (Q : Int → Int → Prop)
    (hseed : Q 6 1)
    (hhigh : ∀ a d, Q a d → Q (a - d - 2) (2 * d + 3))
    (hperiodic : ∀ a d t, Q a d → Q (a + (2 : Int)^k * t) d) :
    ∃ d : Int, Q (d + 1) d := by
  have hall (n : Nat) : Q (ghostHigh n).1 (ghostHigh n).2 := by
    induction n with
    | zero => exact hseed
    | succ n ih =>
      have he := hhigh _ _ ih
      cases hg : ghostHigh n with
      | mk a d =>
        rw [hg] at he
        rw [ghostHigh, hg]
        exact he
  obtain ⟨h, t, ht⟩ := dyadicGhostGate k
  have hw := hperiodic _ _ (-t) (hall h)
  rw [Int.mul_neg] at hw
  have he : (ghostHigh h).1 + -((2 : Int)^k * t) = (ghostHigh h).2 + 1 := by omega
  rw [he] at hw
  exact ⟨_, hw⟩

theorem inductivePredicateHasLargeSum (P : Nat → Nat → Prop)
    (hseed : P 1 1)
    (hlive : ∀ a d, P a d → a ≠ d + 1)
    (hclosed : ∀ a d x y, P a d → step a d = some (x,y) → P x y) :
    ∀ b : Nat, ∃ a d : Nat, P a d ∧ b ≤ a + d := by
  intro b
  induction b with
  | zero => exact ⟨1, 1, hseed, by omega⟩
  | succ b ih =>
    obtain ⟨a, d, hp, hb⟩ := ih
    cases hs : step a d with
    | none => exact (hlive a d hp ((none_iff a d).mp hs)).elim
    | some xy =>
      obtain ⟨x, y⟩ := xy
      have hh := stepSumGrows hs
      exact ⟨x, y, hclosed a d x y hp hs, by omega⟩

#print axioms dyadicInductivePredicateMeetsDiagonal
#print axioms inductivePredicateHasLargeSum


/-- Signed High iteration from any natural starting counters. -/
def ghostFrom (a d : Nat) : Nat → Int × Int
  | 0 => (a, d)
  | n + 1 =>
    let (x, y) := ghostFrom a d n
    (x - y - 2, 2 * y + 3)

theorem ghostFromFormula (a d n : Nat) :
    ghostFrom a d n =
      ((a : Int) + d + 3 + n - ((d : Int) + 3) * 2^n,
        ((d : Int) + 3) * 2^n - 3) := by
  induction n with
  | zero =>
    rw [ghostFrom, Int.pow_zero, Int.mul_one]
    apply Prod.ext
    · change (a : Int) = (a : Int) + d + 3 + 0 - ((d : Int) + 3)
      omega
    · change (d : Int) = (d : Int) + 3 - 3
      omega
  | succ n ih =>
    rw [ghostFrom, ih, Int.natCast_succ, Int.pow_succ]
    have hn : ((d : Int) + 3) * (2^n * 2) = 2 * (((d : Int) + 3) * 2^n) := by ac_rfl
    rw [hn]
    apply Prod.ext
    · change (a : Int) + d + 3 + n - ((d : Int) + 3) * 2^n -
        (((d : Int) + 3) * 2^n - 3) - 2 =
        (a : Int) + d + 3 + ((n : Int) + 1) - 2 * (((d : Int) + 3) * 2^n)
      omega
    · change 2 * (((d : Int) + 3) * 2^n - 3) + 3 =
        2 * (((d : Int) + 3) * 2^n) - 3
      omega

theorem dyadicGhostFromGate (a d k : Nat) :
    ∃ h : Nat, ∃ q : Int,
      (ghostFrom a d h).1 - (ghostFrom a d h).2 - 1 = ((2 : Int)^k) * q := by
  let t : Nat := 2^k - 1
  let u : Nat := k+a+d+5
  let j : Nat := t*u
  let h : Nat := k+j
  have ht : t + 1 = 2^k := by
    have hp : (0 : Nat) < 2^k := Nat.pow_pos (by decide)
    dsimp [t]
    omega
  have hNat : h + a + d + 5 = 2^k * u := by
    rw [← ht, Nat.add_mul, Nat.one_mul]
    dsimp [h, j, u]
    omega
  have hi : (h : Int) + a + d + 5 = (2 : Int)^k * (u : Int) := by
    exact_mod_cast hNat
  refine ⟨h, (u : Int) - 2 * ((d : Int) + 3) * 2^j, ?_⟩
  rw [ghostFromFormula]
  change ((a : Int) + d + 3 + h - ((d : Int) + 3) * 2^h) -
    (((d : Int) + 3) * 2^h - 3) - 1 = _
  have hh : (2 : Int)^h = 2^k * 2^j := by
    change (2 : Int)^(k+j) = _
    rw [Int.pow_add]
  have hm : (2 : Int)^k * (2 * ((d : Int) + 3) * 2^j) =
      2 * (((d : Int) + 3) * (2^k * 2^j)) := by ac_rfl
  rw [hh, Int.mul_sub, hm]
  generalize ((d : Int) + 3) * (2^k * 2^j) = P
  omega

private theorem fromSmallD (T : Nat) (P : Nat → Nat → Prop)
    (hclosed : ∀ a d x y, P a d → step a d = some (x,y) → P x y)
    (a d : Nat) (hp : P a d) (hs : 5*T+8 ≤ a+d) (ha : T<a) :
    ∃ x y : Nat, P x y ∧ T<x ∧ T<y := by
  by_cases hd : T<d
  · exact ⟨a, d, hp, ha, hd⟩
  · have hh : d + 2 ≤ a := by omega
    have hr : step a d = some (a-d-2, 2*d+3) := by simp [step, hh]
    have hg := stepSumGrows hr
    exact fromSmallD T P hclosed _ _ (hclosed a d _ _ hp hr) (by omega) (by omega)
termination_by T+1-d
decreasing_by omega

private theorem fromSmallA (T : Nat) (P : Nat → Nat → Prop)
    (hclosed : ∀ a d x y, P a d → step a d = some (x,y) → P x y)
    (a d : Nat) (hp : P a d) (hs : 5*T+8 ≤ a+d) (hd : T<d) :
    ∃ x y : Nat, P x y ∧ T<x ∧ T<y := by
  by_cases ha : T<a
  · exact ⟨a, d, hp, ha, hd⟩
  · have h₁ : ¬ d + 2 ≤ a := by omega
    have h₂ : a ≠ d + 1 := by omega
    have h₃ : a ≠ d := by omega
    have h₄ : 3*a+1 ≤ d := by omega
    have hr : step a d = some (4*a+6, d-3*a) := by simp [step, h₁, h₂, h₃, h₄]
    have hg := stepSumGrows hr
    exact fromSmallA T P hclosed _ _ (hclosed a d _ _ hp hr) (by omega) (by omega)
termination_by T+1-a
decreasing_by omega

theorem inductivePredicateHasBothLarge (P : Nat → Nat → Prop)
    (hseed : P 1 1)
    (hlive : ∀ a d, P a d → a ≠ d + 1)
    (hclosed : ∀ a d x y, P a d → step a d = some (x,y) → P x y)
    (T : Nat) : ∃ a d : Nat, P a d ∧ T<a ∧ T<d := by
  obtain ⟨a, d, hp, hs⟩ := inductivePredicateHasLargeSum P hseed hlive hclosed (5*T+8)
  by_cases ha : T<a
  · exact fromSmallD T P hclosed a d hp hs ha
  · exact fromSmallA T P hclosed a d hp hs (by omega)

#print axioms ghostFromFormula
#print axioms dyadicGhostFromGate
#print axioms inductivePredicateHasBothLarge


theorem dyadicAbstractHighFromMeetsDiagonal (a d k : Nat) (Q : Int → Int → Prop)
    (hseed : Q a d)
    (hhigh : ∀ x y, Q x y → Q (x - y - 2) (2 * y + 3))
    (hperiodic : ∀ x y t, Q x y → Q (x + (2 : Int)^k * t) y) :
    ∃ y : Int, Q (y + 1) y := by
  have hall (n : Nat) : Q (ghostFrom a d n).1 (ghostFrom a d n).2 := by
    induction n with
    | zero => exact hseed
    | succ n ih =>
      have he := hhigh _ _ ih
      cases hg : ghostFrom a d n with
      | mk x y =>
        rw [hg] at he
        rw [ghostFrom, hg]
        exact he
  obtain ⟨h, t, ht⟩ := dyadicGhostFromGate a d k
  have hw := hperiodic _ _ (-t) (hall h)
  rw [Int.mul_neg] at hw
  have he : (ghostFrom a d h).1 + -((2 : Int)^k * t) = (ghostFrom a d h).2 + 1 := by omega
  rw [he] at hw
  exact ⟨_, hw⟩

/-- An arithmetic safety invariant may behave arbitrarily in either
small-counter strip. Above both thresholds it is dyadic-residue based. -/
def TailPeriodic (m T : Nat) (P : Nat → Nat → Prop) : Prop :=
  ∀ a d b e : Nat, T < a → T < d → T < b → T < e →
    (∃ i : Int, (b : Int) = a + (m : Int) * i) →
    (∃ j : Int, (e : Int) = d + (m : Int) * j) → P a d → P b e

theorem noDyadicTailInvariant (P : Nat → Nat → Prop) (T k : Nat)
    (hseed : P 1 1)
    (hlive : ∀ a d, P a d → a ≠ d + 1)
    (hclosed : ∀ a d x y, P a d → step a d = some (x,y) → P x y)
    (hperiodic : TailPeriodic (2^k) T P) : False := by
  obtain ⟨a, d, hp, ha, hd⟩ := inductivePredicateHasBothLarge P hseed hlive hclosed T
  let m : Nat := 2^k
  have hm : 1 ≤ m := Nat.pow_pos (by decide)
  have hc : (m : Int) = (2 : Int)^k := by dsimp [m]
  change TailPeriodic m T P at hperiodic
  let Q : Int → Int → Prop := fun x y =>
    ∃ b e : Nat, P b e ∧ T<b ∧ T<e ∧
      (∃ i : Int, (b : Int) = x + (m : Int) * i) ∧
      (∃ j : Int, (e : Int) = y + (m : Int) * j)
  have hQ : Q a d := by
    exact ⟨a, d, hp, ha, hd, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hHigh (x y : Int) (hq : Q x y) : Q (x-y-2) (2*y+3) := by
    obtain ⟨b, e, hb, hbt, het, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hq
    let B : Nat := b + (e+T+3)*m
    have hmul : e+T+3 ≤ (e+T+3)*m := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (e+T+3) hm
    have hguard : e+2 ≤ B := by dsimp [B]; omega
    have hra : T < B-e-2 := by dsimp [B]; omega
    have hr : step B e = some (B-e-2,2*e+3) := by simp [step, hguard]
    have hLiftNat : B = b+m*(e+T+3) := by
      dsimp [B]
      rw [Nat.mul_comm m (e+T+3)]
    have hLift : (B : Int) = (b : Int)+(m : Int)*((e+T+3 : Nat) : Int) := by
      exact_mod_cast hLiftNat
    have hb' : P B e := hperiodic b e B e hbt het (by dsimp [B]; omega) het
      ⟨_, hLift⟩ ⟨0, by simp⟩ hb
    refine ⟨B-e-2, 2*e+3, hclosed B e _ _ hb' hr, hra, by omega, ?_, ?_⟩
    · refine ⟨i+((e+T+3 : Nat) : Int)-j, ?_⟩
      have hN : ((B-e-2 : Nat) : Int) = (B : Int)-(e : Int)-2 := by
        rw [Int.natCast_sub (show 2 ≤ B-e by omega),
          Int.natCast_sub (show e≤B by omega)]
        rfl
      simp only [hN,hLift,hi,hj,Int.mul_sub,Int.mul_add]
      omega
    · refine ⟨2*j, ?_⟩
      simp only [Int.natCast_add, Int.natCast_mul, hj]
      have hcomm : (m : Int)*(2*j) = 2*((m : Int)*j) := by ac_rfl
      rw [hcomm]
      omega
  have hPer (x y t : Int) (hq : Q x y) : Q (x+(2 : Int)^k*t) y := by
    obtain ⟨b,e,hb,hbt,het,⟨i,hi⟩,hj⟩ := hq
    refine ⟨b,e,hb,hbt,het,⟨i-t,?_⟩,hj⟩
    rw [← hc, Int.mul_sub]
    omega
  obtain ⟨y, hy⟩ := dyadicAbstractHighFromMeetsDiagonal a d k Q hQ hHigh hPer
  obtain ⟨b,e,hb,hbt,het,⟨i,hi⟩,⟨j,hj⟩⟩ := hy
  have hp' : P (e+1) e := hperiodic b e (e+1) e hbt het (by omega) het
    ⟨j-i, by simp only [Int.natCast_add, Int.mul_sub]; omega⟩
    ⟨0, by simp⟩ hb
  exact hlive _ _ hp' rfl

#print axioms dyadicAbstractHighFromMeetsDiagonal
#print axioms noDyadicTailInvariant


/-- The anchor giving a genuine block of h High moves, then the
terminal diagonal, in the chosen phase c. -/
def preparedHighAnchor (h c : Nat) : Nat :=
  2^h * (2*(c+3)) - (c+5+h)

private theorem twoPowGeIndexPlusOne (h : Nat) : h+1 ≤ 2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ]
    omega

private theorem preparedAnchorBudget (h c : Nat) :
    c+5+h+(c+1+h) ≤ 2^h * (2*(c+3)) := by
  have hp := twoPowGeIndexPlusOne h
  have hm := Nat.mul_le_mul_right (2*(c+3)) hp
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hh : h*2 ≤ h*(2*(c+3)) := Nat.mul_le_mul_left h (by omega)
  omega

theorem preparedAnchorLarge (h c : Nat) : c+1+h ≤ preparedHighAnchor h c := by
  have hp := preparedAnchorBudget h c
  unfold preparedHighAnchor
  omega

theorem preparedAnchorNext (h c : Nat) :
    step (preparedHighAnchor (h+1) c) c =
      some (preparedHighAnchor h (2*c+3), 2*c+3) := by
  have hg : c+2 ≤ preparedHighAnchor (h+1) c := by
    have hh := preparedAnchorLarge (h+1) c
    omega
  simp only [step, if_pos hg, Option.some.injEq, Prod.mk.injEq, and_true]
  unfold preparedHighAnchor
  rw [Nat.pow_succ, Nat.mul_assoc]
  have hx : 2 * (2*(c+3)) = 2*(2*c+3+3) := by omega
  rw [hx, Nat.sub_sub, Nat.sub_sub]
  congr 1
  omega

theorem preparedHighAnchorHalts (h c : Nat) :
    ∃ d : Nat, run h (preparedHighAnchor h c, c) = some (d+1,d) := by
  induction h generalizing c with
  | zero =>
    exact ⟨c, by simp only [run, preparedHighAnchor, Nat.pow_zero, Nat.one_mul,
      Option.some.injEq, Prod.mk.injEq, and_true]; omega⟩
  | succ h ih =>
    obtain ⟨d, hd⟩ := ih (2*c+3)
    refine ⟨d, ?_⟩
    rw [run, preparedAnchorNext]
    exact hd

#print axioms preparedAnchorLarge
#print axioms preparedAnchorNext
#print axioms preparedHighAnchorHalts


theorem dyadicPreparedAnchorCongruence (a c k lower : Nat) :
    ∃ h : Nat, ∃ t : Int, lower ≤ h ∧
      (preparedHighAnchor h c : Int) = a + (2 : Int)^k * t := by
  let b := k+lower
  let v : Nat := 2^k-1
  let u := b+a+c+5
  let j := v*u
  let h := b+j
  have hv : v+1 = 2^k := by
    have hh : (0 : Nat) < 2^k := Nat.pow_pos (by decide)
    dsimp [v]
    omega
  have hNat : h + a + c + 5 = 2^k * u := by
    rw [← hv,Nat.add_mul,Nat.one_mul]
    dsimp [h,j,u]
    omega
  have hi : (h : Int) + a + c + 5 = (2 : Int)^k * (u : Int) := by
    exact_mod_cast hNat
  have hSub : c+5+h ≤ 2^h * (2*(c+3)) := by
    have hb := preparedAnchorBudget h c
    omega
  have hh : (2 : Int)^h = 2^k * 2^(lower+j) := by
    have ha : h = k+(lower+j) := by dsimp [h,b]; omega
    rw [ha,Int.pow_add]
  refine ⟨h, (2 : Int)^(lower+j)*(2*((c : Int)+3)) - (u : Int),
    by dsimp [h,b]; omega, ?_⟩
  rw [preparedHighAnchor, Int.natCast_sub hSub]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  change (2 : Int)^h*(2*((c : Int)+3))-((c : Int)+5+h) =
    a+2^k*(2^(lower+j)*(2*((c : Int)+3))-(u : Int))
  have hmul : (2 : Int)^k * (2^(lower+j)*(2*((c : Int)+3))) =
      (2^k * 2^(lower+j))*(2*((c : Int)+3)) := by ac_rfl
  rw [hh,Int.mul_sub,hmul]
  generalize (2 : Int)^k * 2^(lower+j) * (2*((c : Int)+3)) = P
  omega

theorem dyadicPreparedTerminalDense (a c k lower : Nat) :
    ∃ A h D : Nat, lower ≤ A ∧
      (∃ t : Int, (A : Int) = a + (2 : Int)^k * t) ∧
      run h (A,c) = some (D+1,D) := by
  obtain ⟨h,t,hlo,hres⟩ := dyadicPreparedAnchorCongruence a c k lower
  obtain ⟨D,hD⟩ := preparedHighAnchorHalts h c
  have hl := preparedAnchorLarge h c
  exact ⟨_,h,D,by omega,⟨t,hres⟩,hD⟩

#print axioms dyadicPreparedAnchorCongruence
#print axioms dyadicPreparedTerminalDense

end BB6.F321
