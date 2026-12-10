import H452Rooted2592BandsAndHead
import H452OrdinaryRetainedSpend

namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- A debit ledger cannot hold indefinitely at one unchanged coordinate.
The upper bound is phrased in physical widths, before the encoded
factor of four in `DTwoSuffixSpent`. -/
theorem h452SuffixDebitCap (q len d w cap : Nat) (L R : List Nat)
    (lo : 1≤d) (hi : d≤len) (read : L.reverse[d]?=some w)
    (debit : DTwoSuffixSpent q len L R)
    (bound : w<(cap+1)*4^d) :
    q≤cap := by
  obtain ⟨a,b,A,_,eq⟩ := debit d lo hi
  have E : a=w := Option.some.inj (A.symm.trans read)
  subst a
  rw [Nat.pow_succ,show q*(4^d*4)=4*(q*4^d) by ac_rfl] at eq
  have Q : q*4^d≤w := by omega
  by_cases H : q≤cap
  · exact H
  · have H' : cap+1≤q := by omega
    have K := Nat.mul_le_mul_right (4^d) H'
    omega

private theorem scale2592Depth801Cap :
    h452Scale2592Front 0 < (8703:Nat)*4^801 := by decide +kernel

/-- Exact, untagged depth 801 on a single actual scale-2592 donor.
Any later path claimed to reuse the inherited-debit ledger all
the way through depth 801 cannot have spent 8703 normalized units.
This does not assert a future path obeys the ledger. -/
theorem blankH452HasDepth801Cap :
    ∃ (r : DTwoArithmetic) (w : Nat), MacroAt r.time r.config ∧
      10^784≤r.time ∧ r.N=4^1296 ∧
      ((r.head::r.tailWidths)++[2]).reverse[801]?=some w ∧
      w < (8703:Nat)*4^801 := by
  obtain ⟨p,r,_,_,Len,Run,At,N,_,_,T,_,Front,_,_⟩ :=
    blankH452MarkedThrough2592BandsAndHead
  have L := (h452WeakOrdinaryClosedClock 146 p r (by omega) Run).1
  have I : 800<r.tailWidths.reverse.length := by rw [List.length_reverse]; omega
  have F := Front 0 (by decide)
  change r.tailWidths.reverse[800]?.getD 0=h452Scale2592Front 0 at F
  have ER : r.tailWidths.reverse[800]?=some (h452Scale2592Front 0) := by
    rw [List.getElem?_eq_getElem I,Option.getD_some] at F
    exact (List.getElem?_eq_getElem I).trans (congrArg some F)
  refine ⟨r,h452Scale2592Front 0,At,T,N,?_,scale2592Depth801Cap⟩
  rw [List.reverse_append,List.reverse_cons,List.reverse_cons,List.reverse_nil,List.nil_append]
  change ([2]++(r.tailWidths.reverse++[r.head]))[801]?=_
  rw [List.singleton_append,show (801:Nat)=800+1 by decide,List.getElem?_cons_succ,List.getElem?_append_left I]
  exact ER

#print axioms h452SuffixDebitCap
#print axioms blankH452HasDepth801Cap
end BB6.H452
