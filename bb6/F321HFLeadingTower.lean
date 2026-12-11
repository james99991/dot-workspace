import F321HFReverseBits
import F321G12ReverseTerminal

set_option maxHeartbeats 600000
namespace BB6.F321

def hfComplement (tail : List HFBlock) : Int :=
  ((hfReverseFold tail).delta:Int)-((hfReverseFold tail).alpha:Int)-1

theorem hfFoldAppendFar (tail : List HFBlock) (m : Nat) :
    hfReverseFold (tail++[.far m])=hfReversePush (hfReverseFold tail) (.far m) := by
  simp [hfReverseFold,List.foldl_append]

/-- Pull out any initial Far tower, retaining every guarded move in
the arbitrary suffix. The quotient is the actual shifted first
counter before the tower, not an unconstrained modular witness. -/
theorem hfLeadingTowerLedger {tail : List HFBlock} {m : Nat} {s t : Nat×Nat}
    (R : HFReverseRun (tail++[.far m]) t s) :
    let l := hfReverseFold tail
    let C := hfComplement tail
    (((l.delta:Int)*4^m)-C)*((s.1:Int)+2) =
      ((t.1:Int)+2)+C*((hfD s:Int)+(l.sigma:Int)+6*(m:Int))+
        (l.beta:Int)-(l.delta:Int)*(l.sigma:Int) := by
  let l := hfReverseFold tail
  let C := hfComplement tail
  let f : Int := (4:Int)^m
  have E := hfReverseFoldSound R
  rw [hfFoldAppendFar] at E
  obtain ⟨M,D⟩ := E
  change hfSum s+(l.sigma+6*m)=hfSum t at M
  change (4^m*l.delta)*hfD s+(l.beta+l.delta*((4^m-1)*l.sigma+6*m*4^m)) =
    hfD t+(l.alpha+l.delta*(4^m-1))*hfSum t at D
  have pos : 1≤(4:Nat)^m := Nat.pow_pos (by decide)
  have MD := congrArg (fun n : Nat => (n:Int)) M
  have DD := congrArg (fun n : Nat => (n:Int)) D
  clear M D
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
    Int.natCast_sub pos] at MD DD
  have MS : (hfSum s:Int)=(s.1:Int)+2+(hfD s:Int) := by
    simp [hfSum,hfD]; omega
  have MT : (hfSum t:Int)=(t.1:Int)+2+(hfD t:Int) := by
    simp [hfSum,hfD]; omega
  change ((l.delta:Int)*f-C)*((s.1:Int)+2) =
    ((t.1:Int)+2)+C*((hfD s:Int)+(l.sigma:Int)+6*(m:Int))+
      (l.beta:Int)-(l.delta:Int)*(l.sigma:Int)
  have HC : C=(l.delta:Int)-(l.alpha:Int)-1 := rfl
  change (hfSum s:Int)+((l.sigma:Int)+6*(m:Int))=(hfSum t:Int) at MD
  change f*(l.delta:Int)*(hfD s:Int)+
    ((l.beta:Int)+(l.delta:Int)*((f-1)*(l.sigma:Int)+6*(m:Int)*f))=
    (hfD t:Int)+((l.alpha:Int)+(l.delta:Int)*(f-1))*(hfSum t:Int) at DD
  rw [MS,MT] at MD
  rw [MT] at DD
  rw [HC]
  clear pos R HC MS MT
  generalize f=F at DD ⊢
  grind

/-- The moving denominator for an initial tower, with all trailing
branch bits retained in the fixed complement C. -/
theorem hfLeadingTowerBitLedger {tail : List HFBlock} {m : Nat} {s t : Nat×Nat}
    (R : HFReverseRun (tail++[.far m]) t s) :
    let l := hfReverseFold tail
    let C := hfComplement tail
    let w := (hfForwardBits tail).length+2*m
    ((2:Int)^w-C)*((s.1:Int)+2) =
      ((t.1:Int)+2)+C*((hfD s:Int)+(l.sigma:Int)+6*(m:Int))+
        (l.beta:Int)-(l.delta:Int)*(l.sigma:Int) := by
  have E := hfLeadingTowerLedger R
  dsimp only at E ⊢
  have F := congrArg (fun n : Nat => (n:Int)) (hfReverseBitsExact tail).2
  simp only [Int.natCast_pow] at F
  rw [F, Int.pow_add, Int.pow_mul, show (2:Int)^2=4 by decide]
  rwa [F] at E

#print axioms hfLeadingTowerBitLedger
end BB6.F321
