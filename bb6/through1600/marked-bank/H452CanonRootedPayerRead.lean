import H452CanonRootedResidualNextFast
import H452CanonExactGate
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

private theorem capPaidWeak (q a b c d : Nat) (W : List Nat)
    (H : h452Normalize33LeftPaidTo q a b c d W) : h452Normalize33LeftPaid a b c d W := by
  induction W generalizing a b c d with
  | nil => exact True.intro
  | cons h W ih =>
    rcases H with ⟨A,B,C,D,E⟩
    exact ⟨A,B,C,by omega,ih _ _ _ _ E⟩

private theorem capDropReindex (V : List Nat) (p v : Nat)
    (H : (p::V)[1143]? = some v) : (V.drop 6)[1136]? = some v := by
  rw [List.getElem?_drop, show 6+1136=1142 by decide]
  exact (List.getElem?_cons_succ (a:=p) (l:=V) (i:=1142)).symm.trans H

/-- The measured rail has not acquired a symbolic offset at entry. -/
theorem rootedActualPayerIndex (e : Nat → Nat) :
    (rootedExitDeep e)[1136]? =
      some (fifthExactPayerAt5008-16*h452Normalize33Reserve 1141) := by
  let X := RX e
  let V := WX e
  let U := X.R.drop 2
  have E : X.R=X.R[0]!::fifthExactPayerAt5008::U := rfl
  have K : U≠[] := by
    intro I
    have H := RXL e
    change X.R.length=151 at H
    rw [E,I] at H
    contradiction
  have L := capPaidWeak 251 X.a X.b X.c X.d V (leftPays251 e)
  have T := h452CanonicalThirdOldExact X V X.R[0]! fifthExactPayerAt5008 U K E L
  change ((2*(h452Normalize33Result X V).p+13)::(h452Normalize33Result X V).R)[V.length+2]? =
    some (fifthExactPayerAt5008-16*h452Normalize33Reserve V.length) at T
  have VL : V.length=1141 := WXL e
  rw [VL] at T
  change ((h452Normalize33Result X V).R.drop 6)[1136]?=_
  exact capDropReindex _ (2*(h452Normalize33Result X V).p+13) _ T

#print axioms rootedActualPayerIndex
end BB6.H452.Symbolic.CanonJoin
