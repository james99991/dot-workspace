import F368StopGraphProduct
import F368CanonicalPath

namespace BB6.F368.StopLeftShape
open BB6.F368.CompactProduct
open BB6.F368.BufferedWire

def leftShort : CompactDFA :=
  ⟨fun q b =>
    if q=0 then (if b=2 then 1 else 0)
    else if q<128 && b<2 then 2*q+b else 256,
   fun q => (2≤q && q<256) && q != 77 && q != 153⟩

private theorem leading (w : List Bool) :
    leftShort.read 0 (bits w)=0 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih

def exceptional (x : Bool) (ell : List Bool) : Prop :=
  x=false ∧ (ell=[false,true,true,false,true] ∨ ell=[false,true,true,false,false,true])

/-- After the head symbol, the DFA stores the entire left word
as a depth-six binary heap index. The two exceptional indices
are the exact two old-left words, not prefixes. -/
theorem readShort (x : Bool) (ell : List Bool) (S : ell.length≤6)
    (E : ¬ exceptional x ell) :
    leftShort.accept (leftShort.read (if x then 3 else 2) (bits ell))=true := by
  cases x <;> (
    cases ell with
    | nil => first | decide | simp [exceptional] at E
    | cons b ell => cases b <;> (
      cases ell with
      | nil => first | decide | simp [exceptional] at E
      | cons b ell => cases b <;> (
        cases ell with
        | nil => first | decide | simp [exceptional] at E
        | cons b ell => cases b <;> (
          cases ell with
          | nil => first | decide | simp [exceptional] at E
          | cons b ell => cases b <;> (
            cases ell with
            | nil => first | decide | simp [exceptional] at E
            | cons b ell => cases b <;> (
              cases ell with
              | nil => first | decide | simp [exceptional] at E
              | cons b ell => cases b <;> (
                cases ell with
                | nil => first | decide | simp [exceptional] at E
                | cons b ell => simp only [List.length_cons] at S; omega)))))))

theorem encodedLeftShort (x : Bool) (ell rho : List Bool) (S : ell.length≤6)
    (E : ¬ exceptional x ell) :
    leftShort.accept (leftShort.read 0 (encode x ell rho))=true := by
  unfold encode
  rw [List.append_assoc]
  change leftShort.accept (leftShort.read 0 (bits rho.reverse++2::bit x::bits ell))=true
  rw [show leftShort.read 0 (bits rho.reverse++2::bit x::bits ell)=
      leftShort.read (leftShort.read 0 (bits rho.reverse)) (2::bit x::bits ell) from List.foldl_append]
  rw [leading]
  cases x <;> exact readShort _ ell S E

#print axioms encodedLeftShort
end BB6.F368.StopLeftShape
