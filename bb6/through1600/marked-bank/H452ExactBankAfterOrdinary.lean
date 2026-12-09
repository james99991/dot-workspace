import H452ExposedOffsetReadout

namespace BB6.H452
set_option maxHeartbeats 0

/-- Exact front-bank readouts after a verified ordinary span. -/
theorem h452FrontExactAfterOrdinary (j n x y : Nat)
    (Q : List Nat) (T : List (TokL × Nat)) (p r : DTwoArithmetic)
    (Len : p.tailWidths.length = j+363)
    (Shape : h452StoredPhysicalWidths T = (p.head::p.tailWidths)++[2])
    (Front : H452MarkedFrontBankRead j x y Q T)
    (Run : dTwoCheckedOrdinaryRunWeak n p = some r)
    (i : Nat) (I : i<347) :
    let d := j+16+i
    d < r.tailWidths.length ∧
    r.tailWidths.reverse[d]?.getD 0 = h452LateBankPhysical j x y Q i - n*(56*4^d) := by
  let d := j+16+i
  have K : d < p.tailWidths.length := by dsimp [d]; omega
  have L : (h452StoredPhysicalWidths T).length = j+365 := by
    rw [Shape]
    simp only [List.length_append,List.length_cons,List.length_nil,Len]
  have Pos : (d+1)+(347-i)+1 = (h452StoredPhysicalWidths T).length := by
    rw [L]
    dsimp [d]
    omega
  have X := (List.getElem?_reverse' Pos).trans (Front i I)
  rw [Shape,h452BankPhysicalAtRight p.head p.tailWidths d K] at X
  obtain ⟨R,Y⟩ := h452OrdinaryRetainedRunExact n p r Run d K
  rw [X,Option.getD_some] at Y
  change d < r.tailWidths.length ∧
    r.tailWidths.reverse[d]?.getD 0 = h452LateBankPhysical j x y Q i - n*(56*4^d)
  exact ⟨R,by omega⟩

/-- Exact protected bank after a verified ordinary span. The two
verified expenses are joined on the same right-aligned depth. -/
theorem h452ProtectedExactAfterOrdinary (j n : Nat)
    (P : List Nat) (T : List (TokL × Nat)) (p r : DTwoArithmetic)
    (Len : p.tailWidths.length = j+363)
    (Shape : h452StoredPhysicalWidths T = (p.head::p.tailWidths)++[2])
    (Protected : DTwoSuffixSpent 17 (j+1) P (h452StoredPhysicalWidths T))
    (Run : dTwoCheckedOrdinaryRunWeak n p = some r)
    (d : Nat) (D : 1≤d) (J : d≤j+1) :
    let i := d-1
    i < r.tailWidths.length ∧
    r.tailWidths.reverse[i]?.getD 0 = P.reverse[d]?.getD 0 - (17*4^d+n*(56*4^i)) := by
  let i := d-1
  have I : i < p.tailWidths.length := by dsimp [i]; omega
  obtain ⟨x,y,X,Y,S⟩ := Protected d D J
  rw [Nat.pow_succ] at S
  have E : d=i+1 := by dsimp [i]; omega
  rw [Shape,E,h452BankPhysicalAtRight p.head p.tailWidths i I] at Y
  obtain ⟨R,H⟩ := h452OrdinaryRetainedRunExact n p r Run i I
  rw [Y,Option.getD_some] at H
  change i < r.tailWidths.length ∧
    r.tailWidths.reverse[i]?.getD 0 = P.reverse[d]?.getD 0 - (17*4^d+n*(56*4^i))
  rw [X,Option.getD_some]
  exact ⟨R,by omega⟩

#print axioms h452FrontExactAfterOrdinary
#print axioms h452ProtectedExactAfterOrdinary
end BB6.H452
