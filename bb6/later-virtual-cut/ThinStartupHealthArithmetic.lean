import MixedD2StripMarkLink
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem h452AffineAfterTwoDebits (q v x y : Nat)
    (E : v+2=2*x) (A : 512*y=2*x) :
    2*q+3-v-512*y=2*q+5-4*x := by omega

theorem h452PostThinStartupWord (a b p x y z u s t : Nat) (W R : List Nat)
    (L : W.length=366) (Len : R.length=364)
    (Full : (h452NormalizeStripResult a b W [2*p+1,9]).2.2.1=x::y::z::u::R)
    (i : Nat) (I : i≤348) :
    ((((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14)[i]?).getD 0 =
      2*(b::W)[348-i]'(by simp only [List.length_cons]; omega)+5-17179869184*4^i := by
  let j := 348-i
  have B : j+1<W.length := by dsimp [j]; omega
  obtain ⟨Z,ZE,J,ZAt⟩ := h452StripRailAt a b p W j B
  have JR : W.length-2-j=i+16 := by dsimp [j]; omega
  have D : Z=x::y::z::u::R := ZE.trans Full
  have E : R[i+12]'(by omega)=2*(b::W)[j]'(by simp only [List.length_cons]; omega)+3-postPeelO2Reserve (i+16) := by
    have H := ZAt
    simp only [JR] at H
    simp only [D,show i+16=(((i+12)+1)+1)+1+1 by omega,List.getElem_cons_succ] at H
    simpa only [show (((i+12)+1)+1)+1+1=i+16 by omega] using H
  have PI : i<(((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14).length := by
    simp only [List.length_drop,List.length_cons,clockSweep_length,Len]
    omega
  change (((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14)[i]?.getD 0=_
  rw [List.getElem?_eq_getElem PI,Option.getD_some]
  simp only [List.getElem_drop,show 14+i=(i+12)+1+1 by omega,List.getElem_cons_succ]
  rw [h452ClockSweepNonlastAt 512 R (i+12) (by omega),E]
  have F : (512:Nat)*4^(i+12)=2*4^(i+16) := by
    rw [Nat.pow_add,Nat.pow_add]
    calc
      _ = (512*4^12)*4^i := by ac_rfl
      _ = (2*4^16)*4^i := by rfl
      _ = _ := by ac_rfl
  have G : (4:Nat)*4^(i+16)=17179869184*4^i := by
    rw [Nat.pow_add,Nat.mul_comm (4^i),←Nat.mul_assoc]
  rw [←G]
  exact h452AffineAfterTwoDebits _ _ _ _ (postPeelO2ReserveClosed _) F

theorem h452PostThinStartupHealthTest (a b p x y z u s t : Nat) (W R : List Nat)
    (L : W.length=366) (Len : R.length=364)
    (Full : (h452NormalizeStripResult a b W [2*p+1,9]).2.2.1=x::y::z::u::R)
    (i : Nat) (I : i≤348) :
    2340267520*4^i+9≤((((2*s+7)::(2*t+7)::clockSweep 512 R).drop 14)[i]?).getD 0 ↔
      9760068352*4^i+2≤(b::W)[348-i]'(by simp only [List.length_cons]; omega) := by
  rw [h452PostThinStartupWord a b p x y z u s t W R L Len Full i I]
  omega

#print axioms h452PostThinStartupWord
#print axioms h452PostThinStartupHealthTest
end BB6.H452
