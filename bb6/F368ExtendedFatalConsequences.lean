import F368ExtendedFatal
import F368CleanCounterexample

namespace BB6.F368.ExtendedFatalConsequences
open BB6.F368.TwoSweep
open BB6.F368.BufferedWire
open BB6.F368.CodeWords
open BB6.F368.FiniteProduct
open BB6.F368.AuthenticAllowed (accepted acceptedCanonicalRight)
open BB6.F368.ExtendedFatal (Stable StableTrail stableOfTrail)
open BB6.F368.ExtendedFatalCertificate
open BB6.F368.CleanCounterexample (parentRight preparedStop95)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem readAppend (d : DFA) (q : Nat) (as bs : List Nat) :
    d.read q (as++bs)=d.read (d.read q as) bs := List.foldl_append

private theorem sink (l : List Bool) : safe.read 1 (bits l)=1 := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> exact ih

private theorem stemReject (r l : List Bool)
    (H : safe.read 0 (encode false [true] r)=1) :
    safe.accept (safe.read 0 (encode false (true::l) r))=false := by
  have E : encode false (true::l) r=encode false [true] r++bits l := by
    simp [encode,bits,List.append_assoc]
  rw [E,readAppend,H,sink]
  rfl

theorem noStableStem (r : List Bool) (C : Canonical r)
    (H : safe.read 0 (encode false [true] r)=1)
    (L : Side) (headOne : L 0=true) : ¬ Stable (a false L (pre r zeroSide)) := by
  rintro ⟨x,ell,rho,E,A,B,_,_⟩
  have X : false=x := congrArg Zip.bit E
  subst x
  have R : pre r zeroSide=pre rho zeroSide := congrArg Zip.r E
  have Q := canonicalUnique R C (acceptedCanonicalRight A)
  subst rho
  have LL : pre ell zeroSide 0=true := (congrArg (fun c : Zip => c.l 0) E).symm.trans headOne
  cases ell with
  | nil => contradiction
  | cons b l =>
    have G : b=true := LL
    subst b
    have H' := wordSafeIff (encode false (true::l) r) (encodeAlpha _ _ _)
    change BB6.F368.FatalProductCertificate.allowed.accept
      (BB6.F368.FatalProductCertificate.allowed.read 0 (encode false (true::l) r))=true at A
    rw [A,B,stemReject r l H] at H'
    contradiction

private def r67 : List Bool :=
  [true,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,false,true,false,true]
private def after67 : List Bool :=
  [true,false,true,false,true,true,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true]

theorem preparedStop67 (L : Side) :
    zrun 67 (a false (push true L) (pre r67 zeroSide)) =
      some (d1 L (pre after67 zeroSide)) := by
  rfl

theorem no95OnStableTrail (k : Nat) (L : Side) :
    ¬ StableTrail k (a false (push true L) (pre parentRight zeroSide)) := by
  intro T
  apply noStableStem parentRight (Or.inr ⟨[true,false,true,false,true,false,true,true,true,false,true,false,true,false],rfl⟩)
    (by decide) (push true L) rfl (stableOfTrail T)

theorem no67OnStableTrail (k : Nat) (L : Side) :
    ¬ StableTrail k (a false (push true L) (pre r67 zeroSide)) := by
  intro T
  apply noStableStem r67 (Or.inr ⟨[true,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true,true,false,true,false],rfl⟩)
    (by decide) (push true L) rfl (stableOfTrail T)

#print axioms preparedStop67
#print axioms no95OnStableTrail
#print axioms no67OnStableTrail
end BB6.F368.ExtendedFatalConsequences
