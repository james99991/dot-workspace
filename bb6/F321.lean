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


/-- Sequential composition of exact counter-step certificates, including failure. -/
theorem run_add_exact (m n : Nat) (s : Nat × Nat) :
    run (m+n) s = (run m s).bind (run n) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
    rcases s with ⟨a,d⟩
    rw [Nat.succ_add,run,run]
    cases hs : step a d with
    | none => rfl
    | some t => exact ih t

/-- A fixed-phase arithmetic progression of dyadic stride contains an
actual terminal High block, not just an abstract terminal residue. -/
theorem dyadicProgressionContainsTerminal (start phase k : Nat) :
    ∃ t h D : Nat, run h (start+2^k*t,phase) = some (D+1,D) := by
  obtain ⟨A,h,D,hA,⟨t,ht⟩,hr⟩ := dyadicPreparedTerminalDense start phase k start
  have hp : (0 : Int) < (2 : Int)^k := Int.pow_pos (by decide)
  have htNonneg : 0 ≤ t := by
    apply Classical.byContradiction
    intro hn
    have hm : (2 : Int)^k * t < 0 := Int.mul_neg_of_pos_of_neg hp (by omega)
    omega
  have ht' : (t.toNat : Int) = t := Int.toNat_of_nonneg htNonneg
  have he : A = start+2^k*t.toNat := by
    have heCast : (A : Int) = ((start+2^k*t.toNat : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      change (A : Int) = (start : Int) + (2 : Int)^k * (t.toNat : Int)
      rw [ht',ht]
    exact_mod_cast heCast
  exact ⟨t.toNat,h,D,he ▸ hr⟩

/-- Transfer a terminal witness back through any verified preparation of
an entire anchor progression. The supplied preparation can depend on t. -/
theorem terminalFromDyadicPreparation (P : Nat × Nat → Prop) (start phase k : Nat)
    (prep : ∀ t : Nat, ∃ s n, P s ∧ run n s = some (start+2^k*t,phase)) :
    ∃ s n D, P s ∧ run n s = some (D+1,D) := by
  obtain ⟨t,h,D,hh⟩ := dyadicProgressionContainsTerminal start phase k
  obtain ⟨s,n,hp,hn⟩ := prep t
  exact ⟨s,n+h,D,hp,by rw [run_add_exact,hn]; exact hh⟩

def hfStart (k : Nat) : Nat × Nat := (4*k+2,3*k)
def hfMiddle (k : Nat) : Nat × Nat := (k,6*k+3)

/-- A genuine prepared periodic ray. All guards are checked for every k. -/
theorem preparedHFHigh (k : Nat) :
    step (hfStart k).1 (hfStart k).2 = some (hfMiddle k) := by
  unfold hfStart hfMiddle
  dsimp only [Prod.fst, Prod.snd]
  have hg : 3*k+2 ≤ 4*k+2 := by omega
  simp only [step, if_pos hg, Option.some.injEq, Prod.mk.injEq]
  omega

theorem preparedHFFar (k : Nat) :
    step (hfMiddle k).1 (hfMiddle k).2 = some (hfStart (k+1)) := by
  unfold hfStart hfMiddle
  dsimp only [Prod.fst, Prod.snd]
  have h1 : ¬ (6*k+3)+2 ≤ k := by omega
  have h2 : k ≠ (6*k+3)+1 := by omega
  have h3 : k ≠ 6*k+3 := by omega
  have h4 : 3*k+1 ≤ 6*k+3 := by omega
  simp only [step, if_neg h1, if_neg h2, if_neg h3, if_pos h4,
    Option.some.injEq, Prod.mk.injEq]
  omega

theorem preparedHFAllTime (n k : Nat) :
    ∃ t, run n (hfStart k) = some t :=
  let motive : Nat → Prop := fun n =>
    (∀ k, ∃ t, run n (hfStart k) = some t) ∧
    (∀ k, ∃ t, run n (hfMiddle k) = some t)
  have hh : ∀ n, motive n := by
    intro n
    induction n with
    | zero => exact ⟨fun k => ⟨hfStart k,rfl⟩,fun k => ⟨hfMiddle k,rfl⟩⟩
    | succ n ih =>
      constructor
      · intro k
        obtain ⟨t,ht⟩ := ih.2 k
        refine ⟨t,?_⟩
        change (step (hfStart k).1 (hfStart k).2).bind (run n) = some t
        rw [preparedHFHigh]
        exact ht
      · intro k
        obtain ⟨t,ht⟩ := ih.1 (k+1)
        refine ⟨t,?_⟩
        change (step (hfMiddle k).1 (hfMiddle k).2).bind (run n) = some t
        rw [preparedHFFar]
        exact ht
  (hh n).1 k

#print axioms terminalFromDyadicPreparation
#print axioms preparedHFAllTime


/-- Finite portion of the periodic-itinerary sieve. The covering arithmetic
and the analytic no-gap estimate for q ≥ 2048 are in F321.md. -/
def smallPrimeCandidates : List Nat :=
  (List.range 2048).filter fun p =>
    (p % 4 == 3) && ((List.range 44).all fun i => !(i+2 < p && p % (i+2) == 0))

def smallPowerCandidates : List Nat :=
  smallPrimeCandidates.flatMap fun p =>
    ((List.range 6).map fun i => p^(i+1)).filter (· < 2048)

def inForbiddenInterval (q residue : Nat) : Bool :=
  (5*q < 8*residue) && (8*residue < 6*q)

def validSquarePair (q x y : Nat) : Bool :=
  (Nat.gcd x q == 1) && (Nat.gcd y q == 1) &&
  inForbiddenInterval q (x*x % q) && inForbiddenInterval q ((q-y*y%q)%q)

def periodicSmallSquares : List (Nat × Nat × Nat) :=
  [
    (27,10,8), (81,25,5), (243,13,8), (729,22,14), (49,6,4), (343,15,10), (121,9,6),
    (1331,29,19), (361,16,10), (23,4,10), (529,19,12), (31,12,3), (961,25,16), (43,17,4),
    (1849,34,22), (47,9,4), (59,10,4), (67,7,5), (71,7,5), (79,17,5), (83,12,5),
    (103,13,6), (107,17,6), (127,9,6), (131,15,6), (139,10,6), (151,10,7), (163,11,7),
    (167,11,7), (179,11,7), (191,11,7), (199,12,8), (211,12,8), (223,12,8), (227,12,8),
    (239,13,8), (251,13,8), (263,13,9), (271,14,9), (283,14,9), (307,14,9), (311,14,9),
    (331,15,10), (347,15,10), (359,15,10), (367,16,10), (379,16,10), (383,16,10), (419,17,11),
    (431,17,11), (439,17,11), (443,17,11), (463,18,11), (467,18,11), (479,18,11), (487,18,12),
    (491,18,12), (499,18,12), (503,18,12), (523,19,12), (547,19,12), (563,19,12), (571,19,12),
    (587,20,13), (599,20,13), (607,20,13), (619,20,13), (631,20,13), (643,21,13), (647,21,13),
    (659,21,13), (683,21,14), (691,21,14), (719,22,14), (727,22,14), (739,22,14), (743,22,14),
    (751,22,14), (787,23,15), (811,23,15), (823,23,15), (827,23,15), (839,23,15), (859,24,15),
    (863,24,15), (883,24,15), (887,24,15), (907,24,16), (911,24,16), (919,24,16), (947,25,16),
    (967,25,16), (971,25,16), (983,25,16), (991,25,16), (1019,26,16), (1031,26,17), (1039,26,17),
    (1051,26,17), (1063,26,17), (1087,27,17), (1091,27,17), (1103,27,17), (1123,27,17), (1151,27,17),
    (1163,27,18), (1171,28,18), (1187,28,18), (1223,28,18), (1231,28,18), (1259,29,18), (1279,29,18),
    (1283,29,18), (1291,29,18), (1303,29,19), (1307,29,19), (1319,29,19), (1327,29,19), (1367,30,19),
    (1399,30,19), (1423,30,19), (1427,30,19), (1439,30,19), (1447,31,20), (1451,31,20), (1459,31,20),
    (1471,31,20), (1483,31,20), (1487,31,20), (1499,31,20), (1511,31,20), (1523,31,20), (1531,31,20),
    (1543,32,20), (1559,32,20), (1567,32,20), (1571,32,20), (1579,32,20), (1583,32,20), (1607,32,21),
    (1619,32,21), (1627,32,21), (1663,33,21), (1667,33,21), (1699,33,21), (1723,33,21), (1747,34,21),
    (1759,34,21), (1783,34,22), (1787,34,22), (1811,34,22), (1823,34,22), (1831,34,22), (1847,34,22),
    (1867,35,22), (1871,35,22), (1879,35,22), (1907,35,22), (1931,35,22), (1951,35,23), (1979,36,23),
    (1987,36,23), (1999,36,23), (2003,36,23), (2011,36,23), (2027,36,23), (2039,36,23)
   ]

def tinyPeriodExceptions : List Nat := [3,7,9,11,19]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
/-- Every small eligible prime power is exceptional or explicitly has a
square and a negative square strictly in the forbidden binary-101 interval. -/
theorem periodicSmallSquareCoverage :
    smallPowerCandidates.all (fun q =>
      tinyPeriodExceptions.contains q ||
        periodicSmallSquares.any (fun (n,x,y) => n == q && validSquarePair n x y)) = true := by
  decide

theorem tinyPeriodChecks :
    (2^1 : Nat)%3 = 2 ∧ (2^3 : Nat)%9 = 8 ∧
    (2^5 : Nat)%11 = 10 ∧ (2^9 : Nat)%19 = 18 ∧ (2^3 : Nat)%7 = 1 := by decide

#print axioms periodicSmallSquareCoverage
#print axioms tinyPeriodChecks


theorem step_d_not_multiple_three {a d x y : Nat}
    (hd : d % 3 ≠ 0) (hs : step a d = some (x,y)) : y % 3 ≠ 0 := by
  unfold step at hs
  split at hs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs
    omega
  · split at hs
    · contradiction
    · split at hs
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        omega
      · split at hs
        · simp only [Option.some.injEq, Prod.mk.injEq] at hs
          omega
        · split at hs <;> simp only [Option.some.injEq, Prod.mk.injEq] at hs <;> omega

theorem run_preserves_noThree (n : Nat) (s t : Nat × Nat)
    (hd : s.2 % 3 ≠ 0) (hs : run n s = some t) : t.2 % 3 ≠ 0 := by
  induction n generalizing s with
  | zero =>
    simp only [run,Option.some.injEq] at hs
    exact hs ▸ hd
  | succ n ih =>
    rcases s with ⟨a,d⟩
    rw [run] at hs
    cases he : step a d with
    | none => simp [he] at hs
    | some u =>
      have hu : u.2 % 3 ≠ 0 := step_d_not_multiple_three hd (by simpa using he)
      apply ih u hu
      simpa [he] using hs

theorem authentic_excludes_HF_ray (n k : Nat) :
    run n (1,1) ≠ some (hfStart k) ∧ run n (1,1) ≠ some (hfMiddle k) := by
  constructor <;> intro hh
  · have hn := run_preserves_noThree n (1,1) (hfStart k) (by decide) hh
    simp [hfStart] at hn
  · have hn := run_preserves_noThree n (1,1) (hfMiddle k) (by decide) hh
    have hh3 : (6*k+3)%3 = 0 := by omega
    exact hn hh3

#print axioms step_d_not_multiple_three
#print axioms authentic_excludes_HF_ray

/-- Shifted clock coordinates (T,A) = (a+d+4,a+2).
A Far step equals two virtual zeros; High equals one virtual one. -/
def bitCoords (s : Nat × Nat) : Int × Int :=
  ((s.1 : Int) + s.2 + 4, (s.1 : Int) + 2)

def bitStep (b : Bool) (x : Int × Int) : Int × Int :=
  if b then (x.1+1,2*x.2-x.1) else (x.1+3,2*x.2)

theorem high_is_one_bit (a d : Nat) (hg : d+2 ≤ a) :
    bitCoords (a-d-2,2*d+3) = bitStep true (bitCoords (a,d)) := by
  simp only [bitCoords,bitStep,Prod.fst,Prod.snd, if_true, Prod.mk.injEq]
  simp only [Int.natCast_add, Int.natCast_mul]
  have hda : d ≤ a := by omega
  have h2 : 2 ≤ a-d := by omega
  rw [Int.natCast_sub h2,Int.natCast_sub hda]
  omega

theorem far_is_two_bits (a d : Nat) (hg : 3*a+1 ≤ d) :
    bitCoords (4*a+6,d-3*a) = bitStep false (bitStep false (bitCoords (a,d))) := by
  have ha : 3*a ≤ d := by omega
  apply Prod.ext
  · change ((4*a+6 : Nat) : Int) + ((d-3*a : Nat) : Int) + 4 =
      (a : Int)+d+4+3+3
    rw [Int.natCast_sub ha]
    simp only [Int.natCast_add,Int.natCast_mul]
    omega
  · change ((4*a+6 : Nat) : Int) + 2 = 2*(2*((a : Int)+2))
    simp only [Int.natCast_add,Int.natCast_mul]
    omega

/-- State (T,A,V), with V the weighted accumulator for the consumed prefix.
The virtual map is affine; its geometry alone is not a guard certificate. -/
def bitLedgerStep (x : Int × Int × Int) (b : Bool) : Int × Int × Int :=
  ((bitStep b (x.1,x.2.1)).1, (bitStep b (x.1,x.2.1)).2,
    2*x.2.2+(if b then x.1 else 0))

theorem bitLedgerStep_mass (x : Int × Int × Int) (b : Bool) :
    (bitLedgerStep x b).2.1 + (bitLedgerStep x b).2.2 =
      2*(x.2.1+x.2.2) := by
  cases b <;> simp [bitLedgerStep,bitStep] <;> omega

/-- Exact telescope: A_n+V_n=2^n(A_0+V_0), for any virtual word. -/
theorem bitLedger_mass (bs : List Bool) (x : Int × Int × Int) :
    (bs.foldl bitLedgerStep x).2.1+(bs.foldl bitLedgerStep x).2.2 =
      (2 : Int)^bs.length*(x.2.1+x.2.2) := by
  induction bs generalizing x with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, bitLedgerStep_mass, Int.pow_succ, Int.mul_assoc]

theorem bitLedger_clock (bs : List Bool) (x : Int × Int × Int) :
    (bs.foldl bitLedgerStep x).1 = x.1+3*(bs.length : Int)-2*((bs.count true : Nat) : Int) := by
  induction bs generalizing x with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons,ih,List.length_cons]
    cases b <;> simp [bitLedgerStep,bitStep] <;> omega

/-- The gate can be read directly from the weighted bit ledger. -/
theorem bitLedger_gate (bs : List Bool) (x : Int × Int × Int) :
    let r := bs.foldl bitLedgerStep x
    2*r.2.1 = r.1+1 ↔
      (2 : Int)^(bs.length+1)*(x.2.1+x.2.2) = r.1+1+2*r.2.2 := by
  dsimp only
  have hm := bitLedger_mass bs x
  rw [Int.pow_succ]
  have h2 : (2 : Int)^bs.length * 2 * (x.2.1+x.2.2) =
      2*((2 : Int)^bs.length*(x.2.1+x.2.2)) := by ac_rfl
  rw [h2,← hm]
  omega

#print axioms bitLedger_gate
#print axioms high_is_one_bit
#print axioms far_is_two_bits
#print axioms bitLedger_mass
#print axioms bitLedger_clock
/-- The guarded High test at visit j, phrased using the initial counters. -/
def highBlockGood (a d j : Nat) : Prop :=
  2*(d+3)*2^j ≤ a+d+j+4

/-- The guarded Far test at visit j, phrased using the initial counters. -/
def farBlockGood (a d j : Nat) : Prop :=
  4*(a+2)*4^j ≤ a+d+6*j+7

private theorem highBlockGoodDown (a d j : Nat) (hg : highBlockGood a d (j+1)) :
    highBlockGood a d j := by
  unfold highBlockGood at *
  rw [Nat.pow_succ,← Nat.mul_assoc (2*(d+3)) (2^j) 2] at hg
  have hp : 0 < 2*(d+3)*2^j := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by decide))
  omega

private theorem farBlockGoodDown (a d j : Nat) (hg : farBlockGood a d (j+1)) :
    farBlockGood a d j := by
  unfold farBlockGood at *
  rw [Nat.pow_succ,← Nat.mul_assoc (4*(a+2)) (4^j) 4] at hg
  have hp : 2 ≤ 4*(a+2)*4^j := by
    have hh : 1 ≤ 4^j := Nat.pos_of_ne_zero (by simp)
    have h := Nat.mul_le_mul_left (4*(a+2)) hh
    simp only [Nat.mul_one] at h
    omega
  omega

private theorem prefixFromLast (P : Nat → Prop) (down : ∀ j, P (j+1) → P j)
    (n : Nat) (hn : P n) : ∀ j≤n, P j := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i=0 := by omega
    exact hn
  | succ n ih =>
    intro i hi
    by_cases h : i=n+1
    · simpa [h] using hn
    · exact ih (down n hn) i (by omega)

private theorem highBlockGoodShift (a d j : Nat) (h : d+2≤a) :
    highBlockGood (a-d-2) (2*d+3) j ↔ highBlockGood a d (j+1) := by
  unfold highBlockGood
  have hsum : a-d-2+(2*d+3)=a+d+1 := by omega
  rw [hsum,Nat.pow_succ]
  have hmul : 2*(2*d+3+3)*2^j = 2*(d+3)*(2^j*2) := by
    have h' : 2*d+3+3=2*(d+3) := by omega
    rw [h']
    ac_rfl
  rw [hmul]
  omega

private theorem farBlockGoodShift (a d j : Nat) (h : 3*a+1≤d) :
    farBlockGood (4*a+6) (d-3*a) j ↔ farBlockGood a d (j+1) := by
  unfold farBlockGood
  have hsum : 4*a+6+(d-3*a)=a+d+6 := by omega
  rw [hsum,Nat.pow_succ]
  have hmul : 4*(4*a+6+2)*4^j = 4*(a+2)*(4^j*4) := by
    have h' : 4*a+6+2=4*(a+2) := by omega
    rw [h']
    ac_rfl
  rw [hmul]
  omega

theorem highGuardBlock (n a d : Nat) (hg : ∀ j<n, highBlockGood a d j) :
    let D := (d+3)*2^n-3
    D≤a+d+n ∧ run n (a,d)=some (a+d+n-D,D) := by
  induction n generalizing a d with
  | zero => simp [run]
  | succ n ih =>
    have hzero := hg 0 (by omega)
    simp [highBlockGood] at hzero
    have hgate : d+2≤a := by omega
    have ih' := ih (a-d-2) (2*d+3) (fun j hj => (highBlockGoodShift a d j hgate).2 (hg (j+1) (by omega)))
    have hsum : a-d-2+(2*d+3)+n=a+d+(n+1) := by omega
    have hcounter : (2*d+3+3)*2^n=(d+3)*2^(n+1) := by
      have h' : 2*d+3+3=2*(d+3) := by omega
      rw [h',Nat.pow_succ]
      ac_rfl
    dsimp only at ih' ⊢
    rw [hsum,hcounter] at ih'
    simpa [run,step,hgate] using ih'

theorem farGuardBlock (n a d : Nat) (hg : ∀ j<n, farBlockGood a d j) :
    let A := (a+2)*4^n-2
    A≤a+d+6*n ∧ run n (a,d)=some (A,a+d+6*n-A) := by
  induction n generalizing a d with
  | zero => simp [run]
  | succ n ih =>
    have hzero := hg 0 (by omega)
    simp [farBlockGood] at hzero
    have hgate : 3*a+1≤d := by omega
    have hn1 : ¬d+2≤a := by omega
    have hn2 : a≠d+1 := by omega
    have hn3 : a≠d := by omega
    have ih' := ih (4*a+6) (d-3*a) (fun j hj => (farBlockGoodShift a d j hgate).2 (hg (j+1) (by omega)))
    have hsum : 4*a+6+(d-3*a)+6*n=a+d+6*(n+1) := by omega
    have hcounter : (4*a+6+2)*4^n=(a+2)*4^(n+1) := by
      have h' : 4*a+6+2=4*(a+2) := by omega
      rw [h',Nat.pow_succ]
      ac_rfl
    dsimp only at ih' ⊢
    rw [hsum,hcounter] at ih'
    simpa [run,step,hn1,hn2,hn3,hgate] using ih'

theorem highBlockExactExit (n a d : Nat) (hLast : highBlockGood a d n) (hExit : ¬ highBlockGood a d (n+1)) :
    let D := (d+3)*2^(n+1)-3
    let A := a+d+(n+1)-D
    run (n+1) (a,d)=some (A,D) ∧ ¬ D+2≤A := by
  have h := highGuardBlock (n+1) a d
    (fun j hj => prefixFromLast (highBlockGood a d) (highBlockGoodDown a d) n hLast j (by omega))
  have hp : 3≤(d+3)*2^(n+1) := by
    have h' := Nat.mul_le_mul_left (d+3) (show 1≤2^(n+1) from Nat.pos_of_ne_zero (by simp))
    simp only [Nat.mul_one] at h'
    omega
  unfold highBlockGood at hExit
  rw [Nat.mul_assoc] at hExit
  dsimp only at h ⊢
  exact ⟨h.2,by omega⟩

theorem farBlockExactExit (n a d : Nat) (hLast : farBlockGood a d n) (hExit : ¬ farBlockGood a d (n+1)) :
    let A := (a+2)*4^(n+1)-2
    let D := a+d+6*(n+1)-A
    run (n+1) (a,d)=some (A,D) ∧ ¬ 3*A+1≤D := by
  have h := farGuardBlock (n+1) a d
    (fun j hj => prefixFromLast (farBlockGood a d) (farBlockGoodDown a d) n hLast j (by omega))
  have hp : 2≤(a+2)*4^(n+1) := by
    have h' := Nat.mul_le_mul_left (a+2) (show 1≤4^(n+1) from Nat.pos_of_ne_zero (by simp))
    simp only [Nat.mul_one] at h'
    omega
  unfold farBlockGood at hExit
  rw [Nat.mul_assoc] at hExit
  dsimp only at h ⊢
  exact ⟨h.2,by omega⟩

#print axioms highBlockExactExit
#print axioms farBlockExactExit

theorem highBlockHitsGate (n a d : Nat) (hLast : highBlockGood a d n) :
    (∃ x y, run (n+1) (a,d)=some (x,y) ∧ x=y+1) ↔
      2*((d+3)*2^(n+1))=a+d+(n+1)+5 := by
  have hh := highGuardBlock (n+1) a d
    (fun j hj => prefixFromLast (highBlockGood a d) (highBlockGoodDown a d) n hLast j (by omega))
  have hp : 3≤(d+3)*2^(n+1) := by
    have h' := Nat.mul_le_mul_left (d+3) (show 1≤2^(n+1) from Nat.pos_of_ne_zero (by simp))
    simp only [Nat.mul_one] at h'
    omega
  dsimp only at hh
  rw [hh.2]
  constructor
  · rintro ⟨x,y,hxy,hgate⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hxy)
    omega
  · intro hgate
    exact ⟨_,_,rfl,by omega⟩

theorem farBlockHitsGate (n a d : Nat) (hLast : farBlockGood a d n) :
    (∃ x y, run (n+1) (a,d)=some (x,y) ∧ x=y+1) ↔
      2*((a+2)*4^(n+1))=a+d+6*(n+1)+5 := by
  have hh := farGuardBlock (n+1) a d
    (fun j hj => prefixFromLast (farBlockGood a d) (farBlockGoodDown a d) n hLast j (by omega))
  have hp : 2≤(a+2)*4^(n+1) := by
    have h' := Nat.mul_le_mul_left (a+2) (show 1≤4^(n+1) from Nat.pos_of_ne_zero (by simp))
    simp only [Nat.mul_one] at h'
    omega
  dsimp only at hh
  rw [hh.2]
  constructor
  · rintro ⟨x,y,hxy,hgate⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hxy)
    omega
  · intro hgate
    exact ⟨_,_,rfl,by omega⟩

#print axioms highBlockHitsGate
#print axioms farBlockHitsGate

/-- The stored number in a High/Far instruction is its length minus one. -/
inductive BlockOp where
  | high : Nat → BlockOp
  | far : Nat → BlockOp
  | reset : BlockOp
  deriving DecidableEq, Repr

def checkedBlockOp (op : BlockOp) (s : Nat × Nat) : Option ((Nat × Nat) × Nat) :=
  let (a,d) := s
  match op with
  | .high n =>
    if 2*(d+3)*2^n ≤ a+d+n+4 ∧ ¬ 2*(d+3)*2^(n+1) ≤ a+d+(n+1)+4 then
      let D := (d+3)*2^(n+1)-3
      some ((a+d+(n+1)-D,D),n+1)
    else none
  | .far n =>
    if 4*(a+2)*4^n ≤ a+d+6*n+7 ∧ ¬ 4*(a+2)*4^(n+1) ≤ a+d+6*(n+1)+7 then
      let A := (a+2)*4^(n+1)-2
      some ((A,a+d+6*(n+1)-A),n+1)
    else none
  | .reset =>
    if d+2≤a ∨ 3*a+1≤d then none
    else (step a d).map (fun t => (t,1))

def checkedBlockTrace : List BlockOp → (Nat × Nat) → Option ((Nat × Nat) × Nat)
  | [], s => some (s,0)
  | op::ops, s => do
    let (t,k) ← checkedBlockOp op s
    let (u,l) ← checkedBlockTrace ops t
    some (u,k+l)

theorem checkedBlockOpSound (op : BlockOp) (s t : Nat × Nat) (k : Nat)
    (h : checkedBlockOp op s=some (t,k)) : run k s=some t := by
  rcases s with ⟨a,d⟩
  cases op with
  | high n =>
    simp only [checkedBlockOp] at h
    split at h
    · rename_i hyes
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact (highBlockExactExit n a d hyes.1 hyes.2).1
    · contradiction
  | far n =>
    simp only [checkedBlockOp] at h
    split at h
    · rename_i hyes
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact (farBlockExactExit n a d hyes.1 hyes.2).1
    · contradiction
  | reset =>
    simp only [checkedBlockOp] at h
    split at h
    · contradiction
    · rcases hs : step a d with _ | u <;> simp [hs] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [run,hs]

theorem checkedBlockTraceSound (ops : List BlockOp) (s t : Nat × Nat) (k : Nat)
    (h : checkedBlockTrace ops s=some (t,k)) : run k s=some t := by
  induction ops generalizing s t k with
  | nil =>
    simp [checkedBlockTrace] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons op ops ih =>
    unfold checkedBlockTrace at h
    rcases ho : checkedBlockOp op s with _ | ⟨u,i⟩ <;> simp [ho] at h
    rcases ht : checkedBlockTrace ops u with _ | ⟨v,j⟩ <;> simp [ht] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [run_add_exact,checkedBlockOpSound _ _ _ _ ho]
    exact ih _ _ _ ht

theorem checkedBlockTraceTerminal (ops : List BlockOp) (d k : Nat)
    (h : checkedBlockTrace ops (1,1)=some ((d+1,d),k)) :
    run k (1,1)=some (d+1,d) ∧ run (k+1) (1,1)=none := by
  have hs := checkedBlockTraceSound ops _ _ k h
  refine ⟨hs,?_⟩
  rw [run_add_exact,hs]
  have hstop : step (d+1) d=none := (none_iff (d+1) d).2 rfl
  simp [run,hstop]

theorem checkedBlockTraceExample :
    checkedBlockTrace [.reset,.high 0,.reset] (1,1)=some ((18,2),3) := by decide

#print axioms checkedBlockTraceTerminal
#print axioms checkedBlockTraceExample
end BB6.F321
