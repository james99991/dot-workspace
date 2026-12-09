import H452Through2162Early
import H452Through2298FromE2
import H452MarkedAncestorClock

namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096

/-- Physical W width at a one-based right alignment from the terminal W2. -/
def markRightWidth (q : Config) (depth : Nat) : Nat :=
  let ws := q.L.filterMap fun
    | (.W,w) => some (w+1)
    | _ => none
  ws.reverse[depth-1]?.getD 0

def marked2298PhysicalCoordinate : Nat := 800
private def E : Nat := 8*4^(784+14)
private def t := markRightWidth h452Late2298O0P11Target.config marked2298PhysicalCoordinate
private def a := markRightWidth exactE1End29 marked2298PhysicalCoordinate
private def b := markRightWidth h452Late2298O1P0Target.config marked2298PhysicalCoordinate
private def c := markRightWidth exactE2End33 marked2298PhysicalCoordinate
private def m := markRightWidth h452Late2298O2P2Target.config marked2298PhysicalCoordinate

/-- Read the same right-aligned depth at five individually rooted endpoints.
The transfer identities hold on these endpoints, not yet for an arbitrary
future pair of exceptional repairs at a fitted scale. -/
theorem h452RootedMark2298CoordinateTransfers :
    (∃ n, MacroAt n h452Late2298O0P11Target.config) ∧
    (∃ n, MacroAt n exactE1End29) ∧
    (∃ n, MacroAt n h452Late2298O1P0Target.config) ∧
    (∃ n, MacroAt n exactE2End33) ∧
    (∃ n, MacroAt n h452Late2298O2P2Target.config) ∧
    6*t=10*E+30500212 ∧ a=4*t+12*E-30500208 ∧ b=a-7*E ∧
    c=4*b+400*E+15250090 ∧ m=c-63*(7*E) := by
  refine ⟨⟨_,blankH452Through2162⟩,⟨_,blankH452ThroughE1Part28⟩,
    ⟨_,blankH452Through2168FromE1⟩,⟨_,blankH452ThroughE2Part32⟩,
    ⟨_,blankH452Through2298FromE2⟩,?_⟩
  decide +kernel

/-- The normalized exact mark is obtained from the two actual exceptional
transfers and 1+63 ordinary returns, rather than assuming it persists. -/
theorem h452RootedMark2298Exact :
    3*markRightWidth h452Late2298O2P2Target.config marked2298PhysicalCoordinate+
      76250530=136*4^(784+14) := by
  obtain ⟨_,_,_,_,_,I,A,S,B,G⟩ := h452RootedMark2298CoordinateTransfers
  exact h452MarkedRailGivesLaterD2 784 t a b c m I A S B G

#print axioms h452RootedMark2298CoordinateTransfers
#print axioms h452RootedMark2298Exact
end BB6.H452
