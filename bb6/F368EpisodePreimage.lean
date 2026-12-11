import F368WideGate

namespace BB6.F368.EpisodePreimage
open BB6.F368.TwoSweep
open BB6.F368.ThinGate

/-- After F on P the old right P is extended to 10101 (read
head-outward). The right-to-left transducer can keep the final 101
buffered and emit 10. Only the virtual complement of b is read next. -/
theorem fusedF (b : Bool) (L R : Side) :
    zrun 12 (d0 (pre [false,false,b] L) (P R)) =
       some (d0 (push (!b) L) (P (pre [false,true] R))) := by
  change zrun (3+9) _=_
  rw [zrunAdd,fOnP,Option.bind_some,enter]
  rfl

/-- After B on QQ the newer Q is replaced by P; the older Q stays.
Two virtual zeroes precede the remaining unread left tape. -/
theorem fusedB (L R : Side) :
    zrun 12 (d0 (pre [true,true] L) (Q (Q R))) =
       some (d0 (pre [false,false] L) (P (Q R))) := by
  change zrun (3+9) _=_
  rw [zrunAdd,bOnQQ,Option.bind_some,enter]
  rfl

/-- The non-fused predecessor layers cannot close merely by increasing
the cutoff: a prepared stencil can insert arbitrarily many ordinary
normalized returns before the last 12 defined moves to D1. -/
theorem thinDelayLiteral (n : Nat) (L R : Side) :
    ∃ J K,
      zrun (12*n+12) (a true (alternating n (pre [true,true] L)) (thin R)) =
        some (d1 J K) := by
  have E : ∀ (k : Nat) (S : Side),
      alternating k (push false S) = push false (if k=0 then S else push true (alternating (k-1) (push false S))) := by
    intro k S
    cases k <;> rfl
  have H := alternatingReturns n (pre [true,true] L) R
  rw [E] at H
  let S := if n=0 then R else push true (alternating (n-1) (push false R))
  change zrun (12*n) (a true (alternating n (pre [true,true] L)) (thin R)) =
    some (a true (pre [true,true] L) (thin S)) at H
  refine ⟨L,P (P (push false (if n=0 then R else push true (alternating (n-1) (push false R))))),?_⟩
  rw [zrunAdd]
  change (zrun (12*n) (a true (alternating n (pre [true,true] L)) (thin R))).bind _=_
  rw [H,Option.bind_some]
  change zrun (9+3) (a true (pre [true,true] L) (thin S))=_
  rw [zrunAdd,enter,Option.bind_some]
  exact left011 _ _

def preparedEmptyLeft : Zip :=
  a false zeroSide
    (pre [true,false,true,false,false,true,true,true,false,false,true,false,true] zeroSide)

theorem preparedEmptyLeftD1 : ∃ c,
    zrun 65 preparedEmptyLeft=some c ∧ c.q=.d ∧ c.bit=true := by
  exact ⟨_,rfl,rfl,rfl⟩

#print axioms preparedEmptyLeftD1
#print axioms fusedF
#print axioms fusedB
#print axioms thinDelayLiteral
end BB6.F368.EpisodePreimage
