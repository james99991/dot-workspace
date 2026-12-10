import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Decide

namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

def earlyBridgeGapFee : Nat := 26650273304640

/-- Cost of aging a fresh width through k subsequent deposits. -/
def earlyBridgeAgeFee : Nat → Nat
  | 0 => 0
  | k+1 => 8+4*earlyBridgeAgeFee k

/-- The gap's amplified charge plus the preceding two phases, in
the original deep-bank coordinates after the W10 exit. -/
def earlyBridgeDeepFee : Nat :=
  315529120+4^13*earlyBridgeAgeFee 336+4^348*earlyBridgeGapFee

private theorem ageBound (k : Nat) : 3*earlyBridgeAgeFee k+8 = 8*4^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [earlyBridgeAgeFee,Nat.pow_succ]
    omega

theorem earlyBridgeDeepFeeFits :
    earlyBridgeDeepFee+512≤16*4^369 := by
  have B : earlyBridgeAgeFee 336≤8*4^336 := by
    have H := ageBound 336
    omega
  have H := Nat.mul_le_mul_left (4^13) B
  exact Nat.le_trans
    (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left H 315529120)
        (4^348*earlyBridgeGapFee)) 512)
    (by decide +kernel)

/-- The exact complement after the leading digit change and then
k ones, described without expanding the large numeral. -/
def earlyBridgeComplement : Nat → Nat
  | 0 => 1665642081541
  | k+1 => 4*earlyBridgeComplement k-1

theorem earlyBridgeComplementPositive (k : Nat) :
    0<earlyBridgeComplement k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 0<4*earlyBridgeComplement k-1
    omega

theorem earlyBridgeComplementFee (k : Nat) :
    16*earlyBridgeComplement k =
      earlyBridgeGapFee*4^k+earlyBridgeAgeFee (k+1)+8 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have H := earlyBridgeComplementPositive k
    change 16*(4*earlyBridgeComplement k-1) =
      earlyBridgeGapFee*4^(k+1)+(8+4*earlyBridgeAgeFee (k+1))+8
    rw [Nat.pow_succ,←Nat.mul_assoc]
    omega

/-- Conditional only on the source-width formula and the digit
complement. The deposit retains two more physical units than the
combined floor of 4 after both future charges. -/
theorem h452FreshDepositPaysEarlyBridge (k scale P V a : Nat)
    (C : P+earlyBridgeComplement k=scale)
    (F : 16*scale+4≤V)
    (A : a=V-16*P-6) :
    earlyBridgeGapFee*4^k+earlyBridgeAgeFee (k+1)+6≤a := by
  have K := earlyBridgeComplementFee k
  omega

private theorem oldDeepAbstract (P x y q : Nat) (D : P+x≤y) (K : q+512≤1024*x) :
    16*P*4^3+512+q≤1024*y := by
  change 16*P*64+512+q≤1024*y
  omega

/-- A deficit of 4^366 in the digit prefix pays the aggregate old
rail fee, including W10's additive 512, before any individual rail
is considered. -/
theorem h452OldDeepWidthPaysEarlyBridge (P : Nat)
    (D : P+4^366≤4^1136) :
    16*P*4^3+512+earlyBridgeDeepFee≤16*4^1139 := by
  have E : 16*4^369=1024*4^366 := by decide +kernel
  have T : 16*4^1139=1024*4^1136 := by decide +kernel
  rw [T]
  exact oldDeepAbstract P (4^366) (4^1136) earlyBridgeDeepFee D
    (E ▸ earlyBridgeDeepFeeFits)

#print axioms h452FreshDepositPaysEarlyBridge
#print axioms h452OldDeepWidthPaysEarlyBridge
end BB6.H452
