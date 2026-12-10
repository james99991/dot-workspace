import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Literal continuation from the first boundary, when the marked even
right head is handled without summarizing a tall core. The seven
original macro moves transfer it unchanged to the left head. -/
theorem h452PayerSevenLiteral {n : Nat} (a u v : Nat)
    (T : List (TokL × Nat)) (S : List Nat)
    (H : MacroAt n
      ⟨.mBR,(.O,2)::(.W,u)::(.O,1)::(.W,0)::T,
        oddRelayFeed ((2*a+1)::v::S)⟩) :
    MacroAt (n+7)
      ⟨.mBR,(.O,2)::(.W,2*a+1)::(.O,1)::(.W,u)::(.O,1)::(.W,0)::T,
        oddRelayFeed (v::S)⟩ := by
  let L : List (TokL × Nat) := (.O,1)::(.W,0)::T
  let R : List (TokR × Nat) := corePack (v::S)
  have H1 : MacroAt (n+1)
      ⟨.mAR,(.O,0)::(.W,0)::(.O,0)::(.W,u)::L,(.O,0)::(.W,2*a+1)::R⟩ :=
    .next H (by core_step)
  have H2 : MacroAt (n+2)
      ⟨.mFL,(.O,0)::(.W,0)::(.O,0)::(.W,u)::L,(.Z,0)::(.W,2*a+1)::R⟩ :=
    .next H1 (by core_step)
  have H3 : MacroAt (n+3)
      ⟨.mBR,(.O,3)::(.W,u)::L,(.O,0)::(.Z,0)::(.W,2*a+1)::R⟩ :=
    .next H2 (by core_step)
  have H4 : MacroAt (n+4)
      ⟨.mAR,(.O,0)::(.W,0)::(.O,1)::(.W,u)::L,(.W,2*a+1)::R⟩ :=
    .next H3 (by core_step)
  have H5 : MacroAt (n+5)
      ⟨.mAR,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,u)::L,R⟩ :=
    .next H4 (by
      simp [stepMacro,R,corePack,pushOL,pushWL,pushZ1L,Nat.add_mod,Nat.add_assoc] <;> omega)
  have H6 : MacroAt (n+6)
      ⟨.mFL,(.O,0)::(.W,2*a+2)::(.O,1)::(.W,u)::L,
        (.Z,0)::(.O,0)::(.W,v)::corePack S⟩ :=
    .next H5 (by simp [stepMacro,R,corePack,pushZ1R,tailOR])
  exact .next H6 (by core_step)

#print axioms h452PayerSevenLiteral
end BB6.H452
