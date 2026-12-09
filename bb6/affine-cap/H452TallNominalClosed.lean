import H452TallClosedGuard
import H452TallNominalEndpoints
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096

theorem h452NominalTall812Pays :
    h452TallClosedCheck 812 (tallBatch0to32Source.head::tallBatch0to32Source.rails)=true := by
  decide +kernel

theorem h452NominalTall813Fails :
    h452TallClosedCheck 813 (tallBatch0to32Source.head::tallBatch0to32Source.rails)=false := by
  decide +kernel

theorem h452NominalTallFourthMaximum :
    (∃ q,h452TallFourthRun 812 tallBatch0to32Source=some q) ∧
      ∀ k q, h452TallFourthRun k tallBatch0to32Source=some q → k≤812 := by
  constructor
  · exact (h452TallFourthClosedGuardIff 812 _ (by decide)).mpr
      ((h452TallClosedCheckIff 812 _).mp h452NominalTall812Pays)
  · intro k q H
    by_cases K : k≤812
    · exact K
    · have E : k=813+(k-813) := by omega
      rw [E,h452TallFourthRunAppend] at H
      cases S : h452TallFourthRun 813 tallBatch0to32Source with
      | none => simp [S] at H
      | some r =>
        have G := (h452TallFourthClosedGuardIff 813 _ (by decide)).mp ⟨r,S⟩
        have C := (h452TallClosedCheckIff 813 _).mpr G
        rw [h452NominalTall813Fails] at C
        cases C

#print axioms h452NominalTall812Pays
#print axioms h452NominalTall813Fails
#print axioms h452NominalTallFourthMaximum
end BB6.H452
