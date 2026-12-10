import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Decide

namespace BB6.H452

def postW10PairedDebit (r : Nat) : Nat := 4^(r+2)

def postW10CycleCount (k : Nat) : Nat := 33*k+79+7*(k+2)+53

def postW10CycleMacros (k : Nat) : Nat :=
  (72*(4^k-1)-k)+(216*4^k+19)+7*(k+2)+105

theorem h452PostW10PairedPays (r a : Nat) (H : 2*postW10PairedDebit r+1≤a) :
    postW10PairedDebit r+1≤a-postW10PairedDebit r ∧
    1≤a-postW10PairedDebit r-postW10PairedDebit r ∧
    a-postW10PairedDebit r-postW10PairedDebit r=a-2*postW10PairedDebit r := by
  omega

/-- After prepending the new deposit, it has k later deposits. Its
age fee exactly cancels the scale part, leaving physical W1. -/
theorem h452PostW10PairedFreshForcesW1 (k : Nat) :
    (4^(k+2)+1)-postW10PairedDebit k=1 := by
  unfold postW10PairedDebit
  omega

theorem h452PostW10PairedDispatchCount (k : Nat) :
    postW10CycleCount k+postW10CycleCount (k+1)+28=80*k+360 := by
  unfold postW10CycleCount
  omega

private theorem kBelowPower (k : Nat) : k+1≤(4:Nat)^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem cycleMacroClosed (k : Nat) :
    postW10CycleMacros k=288*4^k+6*k+66 := by
  have K := kBelowPower k
  unfold postW10CycleMacros
  omega

theorem h452PostW10PairedMacroCount (k : Nat) :
    postW10CycleMacros k+postW10CycleMacros (k+1)+80=1440*4^k+12*k+218 := by
  rw [cycleMacroClosed k,cycleMacroClosed (k+1),Nat.pow_succ]
  omega

#print axioms h452PostW10PairedPays
#print axioms h452PostW10PairedFreshForcesW1
#print axioms h452PostW10PairedMacroCount
end BB6.H452
