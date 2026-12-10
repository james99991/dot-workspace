import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Seven literal moves after the first or third tall core. The first
old right width pays one more, while all deeper widths stay fixed. -/
theorem h452TripleWarmRelay {n : Nat} (a b z : Nat)
    (T : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n
      ⟨.mBR,(.O,1)::(.W,2*a)::(.O,1)::(.W,z)::T,(.W,2*b+2)::R⟩) :
    MacroAt (n+7) ⟨.mBR,(.O,2)::(.W,2*a)::(.Z,0)::(.W,z)::T,
      (.O,0)::(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ := by
  let V : List (TokR × Nat) := (.O,1)::(.W,2*b+1)::R
  let W : List (TokL × Nat) := (.O,0)::(.W,2*a+1)::(.Z,0)::(.W,z)::T
  have H1 : MacroAt (n+1)
      ⟨.mCL,(.O,1)::(.W,2*a)::(.O,1)::(.W,z)::T,(.O,2)::(.W,2*b+1)::R⟩ :=
    .next H (by core_step)
  have H2 : MacroAt (n+2) ⟨.mEL,(.W,2*a)::(.O,1)::(.W,z)::T,(.W,0)::V⟩ :=
    .next H1 (by core_step)
  have H3 : MacroAt (n+3) ⟨.mEL,(.O,1)::(.W,z)::T,(.W,2*a+1)::V⟩ :=
    .next H2 (by simp [stepMacro,pushWR,Nat.add_assoc])
  have H4 : MacroAt (n+4) ⟨.mAR,(.O,0)::(.Z,0)::(.W,z)::T,(.W,2*a+1)::V⟩ :=
    .next H3 (by core_step)
  have H5 : MacroAt (n+5) ⟨.mAR,W,V⟩ := .next H4 (by
    simp [stepMacro,W,pushOL,pushWL,pushZ1L,Nat.add_mod,Nat.add_assoc] <;> omega)
  have H6 : MacroAt (n+6) ⟨.mFL,W,(.Z,0)::(.O,0)::(.W,2*b+1)::R⟩ :=
    .next H5 (by simp [stepMacro,V,pushZ1R,tailOR])
  exact .next H6 (by simp [stepMacro,W,pushOL,pushOR,push01PairsR,tailWL,Nat.add_assoc] <;> omega)

#print axioms h452TripleWarmRelay
end BB6.H452
