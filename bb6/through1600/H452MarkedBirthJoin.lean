import H452WeakOrdinaryPrepay
import H452MarkedAncestorClock

namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def ascBy (p : DTwoArithmetic) (i : Nat) : Nat :=
  p.tailWidths.reverse[i]?.getD 0

/-- The expected mark follows from two exceptional transfer identities.
The birth, the 279 aging payments, and the intervening 1 and 63
ordinary runs are derived from checked run certificates. The two
exceptional identities and their depth alignment are still hypotheses. -/
theorem h452MarkFromTwoExceptionalTransfers
    (j : Nat) (p p0 pA pB pC pM : DTwoArithmetic)
    (Depth : 9≤p.tailWidths.length)
    (Born : dTwoCheckedOrdinaryRunWeak (279+2) p=some p0)
    (Ord1 : dTwoCheckedOrdinaryRunWeak 1 pA=some pB)
    (Ord63 : dTwoCheckedOrdinaryRunWeak 63 pC=some pM)
    (Scale : 512*p.q=8*4^(j+14))
    (IA : p.tailWidths.length+1<pA.tailWidths.length)
    (IC : p.tailWidths.length+1<pC.tailWidths.length)
    (RepairA : let i := p.tailWidths.length+1; let E := 512*p.q
      ascBy pA i=4*ascBy p0 i+12*E-30500208)
    (RepairB : let i := p.tailWidths.length+1; let E := 512*p.q
      ascBy pC i=4*ascBy pB i+400*E+15250090) :
    3*ascBy pM (p.tailWidths.length+1)+76250530=136*4^(j+14) := by
  let i := p.tailWidths.length+1
  let E := 512*p.q
  have E' : E=8*4^(j+14) := Scale
  have Geom : (4:Nat)^i*8=E := by
    have X : i=(p.tailWidths.length-2)+3 := by dsimp [i]; omega
    rw [X,Nat.pow_add,show (4:Nat)^3=64 by decide]
    change 4^(p.tailWidths.length-2)*64*8=512*4^(p.tailWidths.length-2)
    omega
  have Price : 56*4^i=7*E := by omega
  have Init : 6*ascBy p0 i=10*E+30500212 :=
    h452MarkedBirthAge279 E (ascBy p0 i) (h452FirstMintedExactAge 279 p p0 Depth Born).2
  have S := (h452OrdinaryRetainedRunExact 1 pA pB Ord1 i IA).2
  have G := (h452OrdinaryRetainedRunExact 63 pC pM Ord63 i IC).2
  change ascBy pA i=ascBy pB i+1*(56*4^i) at S
  change ascBy pC i=ascBy pM i+63*(56*4^i) at G
  rw [Price,Nat.one_mul] at S
  rw [Price] at G
  have S' : ascBy pB i=ascBy pA i-7*E := by omega
  have G' : ascBy pM i=ascBy pC i-63*(7*E) := by omega
  change ascBy pA i=4*ascBy p0 i+12*E-30500208 at RepairA
  change ascBy pC i=4*ascBy pB i+400*E+15250090 at RepairB
  rw [E'] at Init RepairA S' RepairB G'
  exact h452MarkedRailGivesLaterD2 j _ _ _ _ _ Init RepairA S' RepairB G'

/-- If the two exceptional transfer identities stayed unchanged,
a changed ordinary calendar would preserve the normalized mark
only if its three ages compensate in the ratio 16:4:1. Signed
coordinates make the arithmetic unrelated to truncated subtraction. -/
theorem h452MarkedCalendarDefect (E t a b c m age g1 g2 : Int)
    (Birth : 6*t+42*age*E=11728*E+30500212)
    (RepairA : a=4*t+12*E-30500208)
    (Age1 : b=a-7*g1*E)
    (RepairB : c=4*b+400*E+15250090)
    (Age2 : m=c-7*g2*E) :
    3*m+76250530-17*E=
      21*(16*(279-age)+4*(1-g1)+(63-g2))*E := by
  simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_assoc] at *
  omega

theorem h452MarkedCalendarAgeIff (E t a b c m age g1 g2 : Int) (P : 0<E)
    (Birth : 6*t+42*age*E=11728*E+30500212)
    (RepairA : a=4*t+12*E-30500208)
    (Age1 : b=a-7*g1*E)
    (RepairB : c=4*b+400*E+15250090)
    (Age2 : m=c-7*g2*E) :
    (3*m+76250530=17*E) ↔ 16*age+4*g1+g2=4531 := by
  have H := h452MarkedCalendarDefect E t a b c m age g1 g2 Birth RepairA Age1 RepairB Age2
  constructor
  · intro Mark
    rw [Mark,Int.sub_self] at H
    rcases Int.mul_eq_zero.mp H.symm with J|J
    · omega
    · omega
  · intro Ages
    have D : 16*(279-age)+4*(1-g1)+(63-g2)=0 := by omega
    rw [D,Int.mul_zero,Int.zero_mul] at H
    omega

/-- Keeping the one-cycle middle gap and a 281-cycle ceiling on
the final gap cannot compensate for a large early expiration. -/
theorem h452MarkedCalendarEarlyObstruction (a g : Int) (B : g≤281)
    (Age : a≤265) : 16*a+4*1+g≠4531 := by omega

#print axioms h452MarkedCalendarDefect
#print axioms h452MarkedCalendarAgeIff
#print axioms h452MarkedCalendarEarlyObstruction
#print axioms h452MarkFromTwoExceptionalTransfers
end BB6.H452
