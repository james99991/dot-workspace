import H452CanonDigitEndpointHead
import H452DigitSurvivorGuard

namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem combineFee (z d : Nat) (C : 64*d≤16*z) (P : 315529152≤z) :
    (4128752*z+64*d)+(315529120+32)≤11993088*z := by omega

private theorem nextFeeBound :
    (4128752*4^1137+64*digitPrefixValue rootedFullDigits)+(315529120+32) ≤ 11993088*4^1137 := by
  have E := rootedFullDigitsMarkResidual
  have F := rootedTriplePayerEq
  have G : (4:Nat)^1137=4^1136*4 := by rw [Nat.pow_succ]
  have C : 64*digitPrefixValue rootedFullDigits ≤ 16*4^1137 := by
    rw [G]
    omega
  have P : 315529152≤(4:Nat)^1137 :=
    Nat.le_trans (by decide : 315529152≤(4:Nat)^15)
      (Nat.pow_le_pow_right (by decide) (by decide : 15≤1137))
  exact combineFee _ _ C P

/-- An oversized reserve survives the W10 debit all the way through
the suffix addressed by the first symbolic bridge. This concerns
only funding, not the new bridge's left or right exposed words. -/
theorem h452W10NextFee (R : List Nat) (N : R.length=1286)
    (B : ClockBudget 3604480 R)
    (F : ∀ i (I : i+1<R.length), i≠1136 → 11993088*4^i+1≤R[i]'(by omega)) :
    let V := digitBankRun rootedFullDigits (clockSweep 4128752 R)
    ClockBudget 315529120 (clockSweep 128 (V.drop 2)) := by
  intro V
  have I : 1137<R.length := by omega
  have D := h452DigitOffmarkDrop R 1137 3604480 11993088 I B
    (by intro j J O; exact F j J (by omega))
  let p := 4128752*4^1137+64*digitPrefixValue rootedFullDigits
  have V1 : V.drop 1=clockSweep p (R.drop 1137) := by
    change (digitBankRun rootedFullDigits (clockSweep 4128752 R)).drop 1=_
    rw [h452DigitOffmarkSweep,rootedFullDigitsLength]
  have NL : 1<(V.drop 1).length := by rw [V1,clockSweep_length,List.length_drop,N]; decide
  have P2 : p%2=0 := by
    dsimp only [p]
    omega
  have C : ClockBudget (315529120+32) (V.drop 1) := by
    rw [V1]
    exact (dTwoClockBudgetSweepIff p (315529120+32) (R.drop 1137) P2).2
      (clockBudgetMono nextFeeBound _ D)
  have A := h452CanonicalBudgetDrop (315529120+32) (V.drop 1) C 1 NL
  rw [List.drop_drop,Nat.pow_one] at A
  exact clockBudgetSweep 128 315529120 _ (by decide)
    (clockBudgetMono (by decide : 128+315529120≤(315529120+32)*4) _ A)

#print axioms h452W10NextFee
end BB6.H452.Symbolic.CanonJoin
