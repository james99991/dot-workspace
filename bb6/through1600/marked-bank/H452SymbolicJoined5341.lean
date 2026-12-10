import H452SymbolicJoined4841
import H452SymbolicNext500
namespace BB6.H452.Symbolic
set_option maxRecDepth 8192
private theorem join : actualRepairActiveOut=actualRepairNext500In := rfl
theorem h452RepairThrough5341Symbolic (env : Nat → Nat) (n : Nat)
    (At : MacroAt n (interp env actualRepairToActiveIn)) :
    MacroAt (n+1230328532690444207459532502753662018011157804877431995489495966105598562049648956813226162075467603) (interp env actualRepairNext500Out) := by
  have P := h452RepairThrough4841Symbolic env n At
  rw [join] at P
  have Q := actualRepairNext500Sound env _ P
  rw [Nat.add_assoc] at Q
  exact Q
#print axioms h452RepairThrough5341Symbolic
end BB6.H452.Symbolic
