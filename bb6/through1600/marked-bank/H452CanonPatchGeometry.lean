import H452CanonOtherFloorBase
import H452CanonRootedResidual
namespace BB6.H452.Symbolic.CanonJoin
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
private theorem sweepThirdPatch (f x y m p v : Nat) (U : List Nat) :
    clockSweep f (x::y::p::v::U) =
      (clockSweep f (x::y::m::v::U)).set 2 (p-16*f) := by
  change (x-f)::(y-4*f)::(p-4*(4*f))::clockSweep (4*(4*(4*f))) (v::U) = _
  change _ = (x-f)::(y-4*f)::(p-16*f)::clockSweep (4*(4*(4*f))) (v::U)
  rw [show 4*(4*f)=16*f by omega]

private theorem listDropSetExisting {α : Type} (R : List α) (m k : Nat) (v : α)
    (J : k≤m) : (R.set m v).drop k = (R.drop k).set (m-k) v := by
  induction k generalizing R m with
  | zero => rfl
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases R with
      | nil => rfl
      | cons h R =>
        change (R.set m v).drop k = (R.drop k).set (m+1-(k+1)) v
        rw [Nat.succ_sub_succ_eq_sub]
        exact ih R m (by omega)

theorem patchedCanonicalDeepRel (X : H452Normalize33Tape) (W : List Nat)
    (L : W.length=1141) (N : 3≤X.R.length)
    (P : h452Normalize33LeftPaid X.a X.b X.c X.d W) :
    (h452Normalize33Result (payerPatch X) W).R.drop 6 =
      ((h452Normalize33Result X W).R.drop 6).set 1136 (payerReplacement-16*h452Normalize33Reserve W.length) := by
  let Y := payerPatch X
  have NX : X.R≠[] := by intro I; rw [I] at N; contradiction
  have NY : Y.R≠[] := by
    intro I
    have H : Y.R.length=X.R.length := List.length_set
    rw [I] at H
    simp at H
    omega
  have AX := h452Normalize33Vector X W NX P
  have AY := h452Normalize33Vector Y W NY P
  let A := h452Normalize33Age 0 (h452Normalize33Writes X.a X.b X.c X.d W).reverse
  let f := h452Normalize33Reserve W.length
  let Z := h452Normalize33Result X W
  let Z' := h452Normalize33Result Y W
  change (2*Z.p+13)::Z.R = A++clockSweep f ((2*X.p+13)::X.R) at AX
  change (2*Z'.p+13)::Z'.R = A++clockSweep f ((2*Y.p+13)::Y.R) at AY
  have ALength : A.length=1141 := by
    have LenAge (i : Nat) (R : List Nat) :
        (h452Normalize33Age i R).length=R.length := by
      induction R generalizing i with
      | nil => rfl
      | cons h R ih => simp [h452Normalize33Age,ih]
    have LenWrites (a b c d : Nat) (R : List Nat) :
        (h452Normalize33Writes a b c d R).length=R.length := by
      induction R generalizing a b c d with
      | nil => rfl
      | cons h R ih => simp [h452Normalize33Writes,ih]
    change (h452Normalize33Age 0 (h452Normalize33Writes X.a X.b X.c X.d W).reverse).length=1141
    rw [LenAge,List.length_reverse,LenWrites,L]
  have EX : ∃ y m v U, X.R=y::m::v::U := by
    cases C : X.R with
    | nil => rw [C] at N; contradiction
    | cons y S =>
      cases S with
      | nil => rw [C] at N; contradiction
      | cons m S =>
        cases S with
        | nil => rw [C] at N; contradiction
        | cons v U => exact ⟨y,m,v,U,rfl⟩
  obtain ⟨y,m,v,U,E⟩ := EX
  have S :
      clockSweep f ((2*Y.p+13)::Y.R) =
        (clockSweep f ((2*X.p+13)::X.R)).set 2 (payerReplacement-16*f) := by
    change clockSweep f ((2*X.p+13)::X.R.set 1 payerReplacement)=_
    rw [E]
    exact sweepThirdPatch f (2*X.p+13) y m payerReplacement v U
  have Full :
      ((2*Z'.p+13)::Z'.R) = ((2*Z.p+13)::Z.R).set 1143 (payerReplacement-16*f) := by
    rw [AX,AY,S,List.set_append_right _ _ (by rw [ALength]; decide),ALength]
  have D := congrArg (List.drop 7) Full
  rw [listDropSetExisting _ _ _ _ (by decide : 7≤1143)] at D
  exact D


#print axioms patchedCanonicalDeepRel

end BB6.H452.Symbolic.CanonJoin
