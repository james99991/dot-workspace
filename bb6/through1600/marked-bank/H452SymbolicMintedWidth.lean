import H452RetiredHeadFloor
namespace BB6.H452.Symbolic

def mintedWidth (q i : Nat) : Nat :=
  let E := 512*(4^(i-1148)*q)
  (11728*E+30500212-42*(1292-i)*E)/6

private theorem affineDiv (x y z : Nat) (E : 6*x+y=z) : x=(z-y)/6 := by omega

theorem mintedWidth_eq (p r : DTwoArithmetic) (Lp : p.tailWidths.length=1147)
    (Run : dTwoCheckedOrdinaryRunWeak 146 p=some r)
    (i : Nat) (Lo : 1148≤i) (Hi : i≤1292) :
    r.tailWidths.reverse[i]?.getD 0 = mintedWidth p.q i := by
  let m := i-1148
  let age := 1292-i
  have K : m+(age+2)=146 := by dsimp [m,age]; omega
  have R : dTwoCheckedOrdinaryRunWeak (m+(age+2)) p=some r := by rw [K]; exact Run
  have Eq := (h452WeakMintedDepthReadout m age p r (by omega) R).2
  have IX : p.tailWidths.length+m+1=i := by dsimp [m]; omega
  change 6*(r.tailWidths.reverse[p.tailWidths.length+m+1]?.getD 0)+42*age*(512*(4^m*p.q))=
      11728*(512*(4^m*p.q))+30500212 at Eq
  rw [IX] at Eq
  exact affineDiv _ _ _ Eq

#print axioms mintedWidth_eq
end BB6.H452.Symbolic
