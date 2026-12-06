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

end BB6.F321
