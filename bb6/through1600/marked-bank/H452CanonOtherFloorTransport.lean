import H452CanonOtherFloorInput
import H452CanonPatchGeometry
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

private theorem floorTransportGeneric
    (V R : List Nat) (p j : Nat)
    (E : V.drop 6 = R.set 1136 p)
    (P : ClockBudget 2928 V) (J : j+1<R.length) (N : j≠1136) :
    11993088*4^j+1 ≤ R[j]'(by omega) := by
  have JV : j+1<(V.drop 6).length := by simpa only [E,List.length_set] using J
  have K : 6<V.length := by
    have Z := List.length_drop (i:=6) (l:=V)
    omega
  have B : ClockBudget 11993088 (V.drop 6) := h452CanonicalBudgetDrop 2928 V P 6 K
  rw [E] at B
  have J' : j+1<(R.set 1136 p).length := by simpa only [List.length_set] using J
  have H := h452ClockBudgetInteriorAt 11993088 _ B j J'
  simpa only [List.getElem_set_ne N.symm] using H

private theorem patchedSweepGeneric (X : H452Normalize33Tape) (W : List Nat)
    (N : X.R≠[])
    (B : ClockBudget (h452Normalize33Reserve W.length+732*4^W.length)
      ((2*(payerPatch X).p+13)::(payerPatch X).R))
    (P : h452Normalize33LeftPaidTo 732 X.a X.b X.c X.d W) :
    ClockBudget 2928 (h452Normalize33Result (payerPatch X) W).R := by
  let Y := payerPatch X
  have NY : Y.R≠[] := by
    intro I
    have H : Y.R.length=X.R.length := List.length_set
    rw [I] at H
    exact N (List.eq_nil_of_length_eq_zero H.symm)
  obtain ⟨_,_,G⟩ := h452Normalize33GuardsAndEndBudget 732 Y W NY B P
  exact G

theorem actualPatchedSweep (e : Nat → Nat) :
    ClockBudget 2928 (h452Normalize33Result (payerPatch (RX e)) (WX e)).R :=
  patchedSweepGeneric (RX e) (WX e)
    (fun I => by
      have H := RXL e
      rw [I] at H
      contradiction)
    (actualPatchedInput e) (actualLeftPaid732 e)

theorem actualPatchedSweepShape (e : Nat → Nat) :
    (h452Normalize33Result (payerPatch (RX e)) (WX e)).R.drop 6 =
      (rootedExitDeep e).set 1136 (payerReplacement-16*h452Normalize33Reserve (WX e).length) := by
  let X := RX e
  let W := WX e
  have NX : 3≤X.R.length := by
    have H : X.R.length=151 := RXL e
    omega
  exact patchedCanonicalDeepRel X W (WXL e) NX (paid732Weak X.a X.b X.c X.d W (actualLeftPaid732 e))

/-- The artificially topped-up account changes only the identified width.
All other inequalities therefore apply to the authentic bank. -/
theorem rootedOtherRailsFloor (e : Nat → Nat) (j : Nat)
    (J : j+1<(rootedExitDeep e).length) (N : j≠1136) :
    11993088*4^j+1 ≤ (rootedExitDeep e)[j]'(by omega) :=
  floorTransportGeneric _ _ _ j (actualPatchedSweepShape e) (actualPatchedSweep e) J N

#print axioms rootedOtherRailsFloor
end BB6.H452.Symbolic.CanonJoin
