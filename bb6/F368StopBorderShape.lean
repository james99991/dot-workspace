import F368StopGraphProduct
import F368CanonicalPath

namespace BB6.F368.StopBorderShape
open BB6.F368.CompactProduct
open BB6.F368.BufferedWire

def rightBound (n : Nat) : CompactDFA :=
  ⟨fun q b => if q≤n then (if b=2 then n+2 else q+1) else q,
    fun q => q==n+2⟩

private theorem terminal (n : Nat) (w : List Nat) :
    (rightBound n).read (n+2) w=n+2 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (rightBound n).read ((rightBound n).next (n+2) b) w = _
    rw [show (rightBound n).next (n+2) b=n+2 by simp [rightBound,show ¬ n+2≤n by omega]]
    exact ih

private theorem count (n q : Nat) (w : List Bool) (H : q+w.length≤n) :
    (rightBound n).read q (bits w)=q+w.length := by
  induction w generalizing q with
  | nil => simp [CompactDFA.read,bits]
  | cons b w ih =>
    change (rightBound n).read ((rightBound n).next q (bit b)) (bits w)=q+(w.length+1)
    have Q : q≤n := by simp at H; omega
    rw [show (rightBound n).next q (bit b)=q+1 by cases b <;> simp [rightBound,bit,Q]]
    have U : q+1+w.length≤n := by simp at H; omega
    rw [ih (q+1) U]
    omega

theorem encodedRightBound (n : Nat) (x : Bool) (ell rho : List Bool) (H : rho.length≤n) :
    (rightBound n).accept (rightBound n |>.read 0 (encode x ell rho))=true := by
  unfold encode
  simp only [CompactDFA.read,List.foldl_append]
  change (rightBound n).accept ((rightBound n).read ((rightBound n).read 0 (bits rho.reverse)) (2::bit x::bits ell))=true
  have E := count n 0 rho.reverse (by simpa using H)
  rw [E]
  simp only [Nat.zero_add,List.length_reverse]
  change (rightBound n).accept ((rightBound n).read ((rightBound n).next rho.length 2) (bit x::bits ell))=true
  rw [show (rightBound n).next rho.length 2=n+2 by simp [rightBound,H],terminal]
  simp [rightBound]

#print axioms encodedRightBound
end BB6.F368.StopBorderShape
