import H452ContextTight500
import H452ContextTight1000
import H452ContextTight1500
import H452ContextTight2000
namespace BB6.H452.Symbolic
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def Context2000Start := ContextTight500Start
def Context2000Done := ContextTight2000Done
private theorem glue0 : ContextTight500Done=ContextTight1000Start := rfl
private theorem glue1 : ContextTight1000Done=ContextTight1500Start := rfl
private theorem glue2 : ContextTight1500Done=ContextTight2000Start := rfl
theorem Context2000Sound (u : SL) (env : Nat → Nat) (n : Nat)
    (At : MacroAt n (interp env (addLeftContext u Context2000Start))) :
    MacroAt (n+95704415696513942849074108340184809412) (interp env (addLeftContext u Context2000Done)) := by
  have P0 := ContextTight500Sound u env n At
  rw [glue0] at P0
  have P1 := ContextTight1000Sound u env _ P0
  rw [Nat.add_assoc] at P1
  rw [glue1] at P1
  have P2 := ContextTight1500Sound u env _ P1
  rw [Nat.add_assoc] at P2
  rw [glue2] at P2
  have P3 := ContextTight2000Sound u env _ P2
  rw [Nat.add_assoc] at P3
  exact P3
#print axioms Context2000Sound
end BB6.H452.Symbolic
