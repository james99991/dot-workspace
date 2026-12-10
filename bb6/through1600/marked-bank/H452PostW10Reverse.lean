import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000

/-- Move a headed right width into a new left Z2 packet. The next
right width becomes the exposed, decremented odd width. -/
theorem h452PostW10Reverse7 {n : Nat} (x y : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n
      ⟨.mAR,(.O,0)::(.W,0)::L,(.W,2*x)::(.O,1)::(.W,2*y+1)::R⟩) :
    MacroAt (n+7) ⟨.mAR,(.O,0)::(.W,0)::(.Z,1)::(.W,2*x+1)::L,(.W,2*y)::R⟩ := by
  have H1 : MacroAt (n+1)
      ⟨.mBR,(.W,2*x+1)::L,(.O,2)::(.W,2*y+1)::R⟩ := .next H0 (by cases x <;> simp [stepMacro, pushWL, pushOL, pushZ1L, pushOR, Nat.mul_succ, Nat.add_mod, Nat.mul_mod] <;> omega)
  have H2 : MacroAt (n+2)
      ⟨.mFL,(.O,0)::(.Z,2)::(.W,2*x+1)::L,(.Z,0)::(.O,0)::(.W,2*y)::R⟩ := .next H1 (by core_step)
  have H3 : MacroAt (n+3)
      ⟨.mBR,(.O,0)::(.Z,1)::(.W,2*x+1)::L,(.O,0)::(.Z,0)::(.O,0)::(.W,2*y)::R⟩ := .next H2 (by core_step)
  have H4 : MacroAt (n+4)
      ⟨.mAR,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::(.W,2*x+1)::L,(.O,0)::(.W,2*y)::R⟩ := .next H3 (by core_step)
  have H5 : MacroAt (n+5)
      ⟨.mFL,(.O,0)::(.Z,0)::(.O,0)::(.Z,1)::(.W,2*x+1)::L,(.Z,0)::(.W,2*y)::R⟩ := .next H4 (by core_step)
  have H6 : MacroAt (n+6)
      ⟨.mBR,(.O,1)::(.Z,1)::(.W,2*x+1)::L,(.O,0)::(.Z,0)::(.W,2*y)::R⟩ := .next H5 (by core_step)
  exact .next H6 (by core_step)

def postW10RevPack : List Nat → List (TokR × Nat) → List (TokR × Nat)
  | [], R => R
  | y::W, R => (.O,1)::(.W,2*y+1)::postW10RevPack W R

def postW10RevWrite (x : Nat) (L : List (TokL × Nat)) : List Nat → Nat × List (TokL × Nat)
  | [] => (x,L)
  | y::W => postW10RevWrite y ((.Z,1)::(.W,2*x+1)::L) W

theorem h452PostW10ReverseFold {n : Nat} (x : Nat) (W : List Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H : MacroAt n ⟨.mAR,(.O,0)::(.W,0)::L,(.W,2*x)::postW10RevPack W R⟩) :
    MacroAt (n+7*W.length)
      ⟨.mAR,(.O,0)::(.W,0)::(postW10RevWrite x L W).2,
         (.W,2*(postW10RevWrite x L W).1)::R⟩ := by
  induction W generalizing n x L with
  | nil => simpa [postW10RevPack,postW10RevWrite] using H
  | cons y W ih =>
    have G := h452PostW10Reverse7 x y L (postW10RevPack W R) H
    have Q := ih y ((.Z,1)::(.W,2*x+1)::L) G
    simpa only [postW10RevWrite,List.length_cons,Nat.mul_succ,Nat.add_assoc,
      show 7+7*W.length=7*W.length+7 by omega] using Q

#print axioms h452PostW10Reverse7
#print axioms h452PostW10ReverseFold
end BB6.H452
