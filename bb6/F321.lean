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

end BB6.F321
