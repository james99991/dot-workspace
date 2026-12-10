import H452CanonDigitEndpointHead
import H452CanonOtherFloorTransport
import H452DigitSurvivorGuard
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem fullDigitSpendCap : 64*digitPrefixValue rootedFullDigits ≤ 16*4^1137 := by
  have E := rootedFullDigitsMarkResidual
  have F := rootedTriplePayerEq
  have G : (4:Nat)^1137=4^1136*4 := by rw [Nat.pow_succ]
  rw [G]
  omega

private theorem capPlusExitSpend :
    (4128752*4^1137+64*digitPrefixValue rootedFullDigits)+32 ≤ 11993088*4^1137 := by
  have A := fullDigitSpendCap
  have P : 0<(4:Nat)^1137 := Nat.pow_pos (by decide)
  omega

private theorem endpointW10Guard (R : List Nat) (L : R.length=1286)
    (B : ClockBudget 3604480 R)
    (F : ∀ i (I : i+1<R.length), i≠1136 → 11993088*4^i+1≤R[i]'(by omega))
    (H : (digitBankRun rootedFullDigits (clockSweep 4128752 R))[0]?=some 9) :
    ∃ c S, digitBankRun rootedFullDigits (clockSweep 4128752 R) =
      9::(2*c+33)::S ∧ ClockBudget 128 S := by
  let V := digitBankRun rootedFullDigits (clockSweep 4128752 R)
  have I : 1137<R.length := by omega
  have D := h452DigitOffmarkDrop R 1137 3604480 11993088 I B
    (by intro j J O; exact F j J (by omega))
  let p := 4128752*4^1137+64*digitPrefixValue rootedFullDigits
  have V1 : V.drop 1=clockSweep p (R.drop 1137) := by
    change (digitBankRun rootedFullDigits (clockSweep 4128752 R)).drop 1=_
    rw [h452DigitOffmarkSweep,rootedFullDigitsLength]
  have NL : 1<(V.drop 1).length := by rw [V1,clockSweep_length,List.length_drop,L]; decide
  have P2 : p%2=0 := by
    dsimp only [p]
    omega
  have C : ClockBudget 32 (V.drop 1) := by
    rw [V1]
    exact (dTwoClockBudgetSweepIff p 32 (R.drop 1137) P2).2
      (clockBudgetMono capPlusExitSpend _ D)
  exact h452DigitW10TailShape V NL H C

private theorem baseGuard (R : List Nat) (H : ClockBudget 507904 (clockSweep 3604480 R)) :
    ClockBudget 3604480 R :=
  clockBudgetMono (by decide : 3604480≤4112384) R
    ((dTwoClockBudgetSweepIff 3604480 507904 R (by decide)).1 H)

theorem rootedDigitEndpointW10Guard (e : Nat → Nat) :
    ∃ c S, digitBankRun rootedFullDigits (clockSweep 4128752 (rootedExitDeep e)) =
      9::(2*c+33)::S ∧ ClockBudget 128 S :=
  endpointW10Guard (rootedExitDeep e) (rootedExitDeepLength e)
    (baseGuard _ (rootedExitDeepBudget e)) (rootedOtherRailsFloor e) (rootedDigitEndpointHead e)

#print axioms rootedDigitEndpointW10Guard
end BB6.H452.Symbolic.CanonJoin
