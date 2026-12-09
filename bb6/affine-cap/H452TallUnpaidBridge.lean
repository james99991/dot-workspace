import H452LateBase
namespace BB6.H452

/-- At the first unpaid nonterminal W2, the literal rules do not
complete a tall core. They consume the thin rail and reach B with W2
on the left and the remaining right rails intact. -/
theorem h452TallUnpaidW2ToEvenB {n : Nat} (a c : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n
      ⟨.mBR,(.O,2)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,1)::(.O,1)::(.W,c)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,c)::R⟩ := by
  have h1 : MacroAt (n+1)
      ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,a)::T,(.O,0)::(.W,1)::(.O,1)::(.W,c)::R⟩ :=
    .next h (by core_step)
  have h2 : MacroAt (n+2)
      ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,a)::T,(.Z,0)::(.W,1)::(.O,1)::(.W,c)::R⟩ :=
    .next h1 (by core_step)
  have h3 : MacroAt (n+3)
      ⟨.mBR,(.O,3)::(.W,a)::T,(.O,0)::(.Z,0)::(.W,1)::(.O,1)::(.W,c)::R⟩ :=
    .next h2 (by core_step)
  have h4 : MacroAt (n+4)
      ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,a)::T,(.W,1)::(.O,1)::(.W,c)::R⟩ :=
    .next h3 (by core_step)
  have h5 : MacroAt (n+5)
      ⟨.mAR,(.O,0)::(.W,2)::(.O,1)::(.W,a)::T,(.O,1)::(.W,c)::R⟩ :=
    .next h4 (by core_step)
  have h6 : MacroAt (n+6)
      ⟨.mFL,(.O,0)::(.W,2)::(.O,1)::(.W,a)::T,(.Z,0)::(.O,0)::(.W,c)::R⟩ :=
    .next h5 (by core_step)
  exact .next h6 (by core_step)

/-- The next nonterminal even rail is lifted into the tall left
head, after the unpaid W2 has passed through the even-left bridge. -/
theorem h452TallUnpaidEvenBToTall {n : Nat} (a b c : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (h : MacroAt n
      ⟨.mBR,(.O,2)::(.W,1)::(.O,1)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*b+1)::(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.O,0)::(.W,c)::R⟩ := by
  have h1 : MacroAt (n+1)
      ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,a)::T,
        (.O,0)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ :=
    .next h (by core_step)
  have h2 : MacroAt (n+2)
      ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,1)::(.O,1)::(.W,a)::T,
        (.Z,0)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ :=
    .next h1 (by core_step)
  have h3 : MacroAt (n+3)
      ⟨.mBR,(.O,3)::(.W,1)::(.O,1)::(.W,a)::T,
        (.O,0)::(.Z,0)::(.W,2*b+1)::(.O,1)::(.W,c)::R⟩ :=
    .next h2 (by core_step)
  have h4 : MacroAt (n+4)
      ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,
        (.W,2*b+1)::(.O,1)::(.W,c)::R⟩ :=
    .next h3 (by core_step)
  have h5 : MacroAt (n+5)
      ⟨.mAR,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,
        (.O,1)::(.W,c)::R⟩ :=
    .next h4 (by core_step)
  have h6 : MacroAt (n+6)
      ⟨.mFL,(.O,0)::(.W,2*b+2)::(.O,1)::(.W,1)::(.O,1)::(.W,a)::T,
        (.Z,0)::(.O,0)::(.W,c)::R⟩ :=
    .next h5 (by core_step)
  exact .next h6 (by core_step)

#print axioms h452TallUnpaidEvenBToTall
#print axioms h452TallUnpaidW2ToEvenB
end BB6.H452
