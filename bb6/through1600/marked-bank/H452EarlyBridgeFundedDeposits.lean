import H452EarlyBridgeDigits
import H452EarlyPostW10PaidFold

namespace BB6.H452
set_option exponentiation.threshold 4096

/-- Connect the accounting convention for one old width to the
guard used by the already verified 336-copy transfer. -/
theorem h452EarlyPaidFeeIsFourAges (k : Nat) :
    earlyPaidFee k=4*earlyBridgeAgeFee k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [earlyPaidFee,earlyBridgeAgeFee,ih]
    omega

/-- A deposit furnished by the specified digit-entry rail pays the
next two phases. This theorem does not prove that the listed rail
is the one that actually furnishes the deposit. -/
theorem h452EarlyBridgeDepositSourceSuffices (k V a : Nat) (N : k≤334)
    (F : 16*4^(790+k)+4≤V)
    (A : a=V-16*digitPrefixValue (rootedFullDigits.take (790+k))-6) :
    earlyBridgeGapFee*4^k+earlyBridgeAgeFee (k+1)+6≤a :=
  h452FreshDepositPaysEarlyBridge k (4^(790+k))
    (digitPrefixValue (rootedFullDigits.take (790+k))) V a
    (h452EarlyBridgeDigitComplement k N) F A

#print axioms h452EarlyBridgeDepositSourceSuffices
end BB6.H452
