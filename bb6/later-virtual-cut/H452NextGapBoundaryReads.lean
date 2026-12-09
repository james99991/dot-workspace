import H452F4PredonorCoordinates
import H452NextGapRawAffine
import H452F4PhysicalBank
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem h452GapProtectedRead (a b p x y z u s t : Nat) (U R : List Nat)
    (LU : 366≤U.length) (Len : R.length=364)
    (Full : (h452NormalizeStripResult a b ((U.take 366).map (fun v => v-1)) [2*p+1,9]).2.2.1=x::y::z::u::R)
    (i : Nat) (I : i<344) :
    ((((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14)[i]?).getD 0 =
      2*(U[347-i]'(by omega)-1)+5-17179869184*4^i := by
  let W := (U.take 366).map (fun v => v-1)
  have LW : W.length=366 := by simp [W]; omega
  have P := h452PostThinStartupWord a b p x y z u s t W R LW Len Full i (by omega)
  simp only [show 348-i=(347-i)+1 by omega,List.getElem_cons_succ,W,List.getElem_map,List.getElem_take] at P
  exact P

#print axioms h452GapProtectedRead
end BB6.H452
