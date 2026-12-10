import CanonicalRenewal
namespace BB6.H452
/-- The measured small-family E/Z2 exposure reads the token shape, not
its width. F consumes a unit two macros later. Both tails are arbitrary. -/
theorem h452SmallRepairFirstRead {n : Nat} (x y : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n
      ⟨.mEL,(.Z,1)::(.W,x+1)::L,(.W,y)::R⟩) :
    MacroAt (n+3)
      ⟨.mBR,(.O,2)::(.W,x)::L,(.O,0)::(.Z,0)::(.W,y)::R⟩ := by
  have A : MacroAt (n+1)
      ⟨.mAR,(.O,0)::(.W,x+1)::L,(.O,0)::(.W,y)::R⟩ := .next H rfl
  have F : MacroAt (n+2)
      ⟨.mFL,(.O,0)::(.W,x+1)::L,(.Z,0)::(.W,y)::R⟩ := .next A rfl
  exact .next F rfl
/-- Both sampled reset families expose their first differing value in
this same F connector. It subtracts one without testing the coarse
reserve or inspecting either tail. -/
theorem h452RepairFConsumeExposed {n : Nat} (x : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n ⟨.mFL,(.O,0)::(.W,x+1)::L,R⟩) :
    MacroAt (n+1) ⟨.mBR,(.O,2)::(.W,x)::L,pushOR 1 R⟩ :=
  .next H rfl

#print axioms h452SmallRepairFirstRead
#print axioms h452RepairFConsumeExposed
end BB6.H452
