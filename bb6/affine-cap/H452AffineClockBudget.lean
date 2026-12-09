import H452LateBase
namespace BB6.H452

/-- All right-side caps of an F-four jump. Stored widths are one less than
the literal widths; the last right rail is replenished, not charged. -/
def fFourRightCaps (u : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | w::v::rs => (w-1)/u :: fFourRightCaps (4*u) (v::rs)

theorem fFourRightCaps_exact (rs : List Nat) (u j : Nat)
    (U : 0 < u) (NE : rs ≠ []) :
    ClockBudget (u*j) rs ↔
      (∀ w ∈ rs, w%2=1) ∧ ∀ c ∈ fFourRightCaps u rs, j≤c := by
  induction rs generalizing u with
  | nil => exact False.elim (NE rfl)
  | cons w T ih =>
    cases T with
    | nil => simp [ClockBudget,fFourRightCaps]
    | cons v rs =>
      have U4 : 0 < 4*u := Nat.mul_pos (by decide) U
      rw [ClockBudget,fFourRightCaps,← Nat.mul_assoc,ih (4*u) U4 (by simp)]
      simp only [List.mem_cons, forall_eq_or_imp]
      rw [Nat.le_div_iff_mul_le U, Nat.mul_comm j u]
      constructor <;> intro H
      · obtain ⟨O,C,Os,Cs⟩ := H
        exact ⟨⟨O,Os⟩,by omega,Cs⟩
      · obtain ⟨⟨O,Os⟩,C,Cs⟩ := H
        exact ⟨O,by omega,Os,Cs⟩

/-- The arithmetic cap certificate feeds into the existing checked
machine step; the tape and its ancestry remain explicit hypotheses. -/
theorem fFourRepeatWithCaps {n : Nat} (j p b c : Nat)
    (R : List Nat) (T : List (TokL × Nat))
    (odds : ∀ w ∈ b::c::R, w%2=1)
    (caps : ∀ cap ∈ fFourRightCaps 6 (b::c::R), j≤cap)
    (h : MacroAt n ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p+2*j)::T,
      (.Z,0)::(.O,0)::(.W,b)::corePack (c::R)⟩) :
    ∃ d e S, clockSweep (6*j) (b::c::R)=d::e::S ∧
      MacroAt (n+j*fFourCount R.length)
        ⟨.mFL,(.O,0)::(.W,3)::(.Z,0)::(.W,2*p)::T,
          (.Z,0)::(.O,0)::(.W,d)::corePack (e::S)⟩ ∧
      CoreNoEThree n (j*fFourCount R.length) := by
  exact fFourRepeat j p b c R T
    ((fFourRightCaps_exact _ 6 j (by decide) (by simp)).mpr ⟨odds,caps⟩) h

#print axioms fFourRightCaps_exact
#print axioms fFourRepeatWithCaps
end BB6.H452
