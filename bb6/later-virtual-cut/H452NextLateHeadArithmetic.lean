import Lean
namespace BB6.H452
set_option exponentiation.threshold 4096

/-- The three right rails in front of the twelve moved startup rails,
and the first three deposits, all read directly from the strip input.
Widths here are physical, not zero-based. -/
theorem h452LateHeadReads (s62 s63 s64 s65 s66 s67 q r a b c d e g : Nat)
    (Q : 2*q+9=2*s63+3-2) (R : 2*r+15=2*s62+3-8)
    (A : a=r-2147483644) (B : b=q-2147483644)
    (C : c=(s64-3)-2147483644) (D : d=(s65-3)-2147483643)
    (E : e=(s66-2)-2147483645) (G : g=s67+1)
    (Wide : 4294967296≤s62 ∧ 4294967296≤s63 ∧ 4294967296≤s64 ∧
      4294967296≤s65 ∧ 4294967296≤s66) :
    2*(c+2147483646)+2=2*s64 ∧
    2*(b+2147483641)+2=2*s63-12 ∧
    2*(a+2147483623)+2=2*s62-60 ∧
    2*(d+2147483646)=2*s65 ∧
    2*(e+2147483648)-2=2*s66 ∧
    2*g-2=2*s67 := by
  obtain ⟨W0,W1,W2,W3,W4⟩ := Wide
  omega

/-- The same threshold pays each half-width among the chronological
deposits, and the final two tail anchors have absolute minima. -/
theorem h452LateDepositAndAnchors (k i u a b : Nat)
    (Pay : 96*4^(k-1-i)≤u+1) (A : 24≤a) (B : 5≤b) :
    192*4^(k-1-i)-2≤2*u ∧ 52≤2*a+4 ∧ 14≤2*b+4 := by omega

theorem h452LateTailGeometry (j : Nat) (U : List Nat)
    (J : 2≤j) (L : U.length=j+366) :
    (U.drop 368).length+1=j-1 ∧ (U.drop 368).length=j-2 := by
  simp only [List.length_drop,L]
  omega


/-- Eighteen physical quarters imply the input factor 112 in the newer
bank, at the index used by the first peel. -/
theorem h452LateNewRawOf18Quarters (i t : Nat)
    (Q : 18*4^(i+3)≤4*((44*4^(i+1)+2*t+2)-2)) :
    112*4^i-1≤2*t-1 := by
  rw [Nat.pow_add (4:Nat) i 3,Nat.pow_add (4:Nat) i 1] at Q
  simp only [show (4:Nat)^3=64 by decide,show (4:Nat)^1=4 by decide] at Q
  omega

/-- Sufficient newer-band reserve, conditional on transporting the
four recorded debits and the fixed mixed offset. This does not claim
that eighteen quarters are necessary, or reached by the blank orbit. -/
theorem h452LateDeepPreimage18 (i raw a c cut slope b k offset l : Nat)
    (I : 20≤i) (P : 112*4^i-1≤raw) (A : a=raw-(16*4^i-2))
    (C : a-12*4^i≤c) (Cut : cut=c-28*4^i)
    (Slope : slope≤4*4^i) (B : 2*b+5=cut-slope)
    (K : k≤3) (Off : offset≤76250533)
    (Slot : l=((2*b+3-k)-offset)/2-1) :
    48*4^i≤2*l+2 := by
  have B0 : 76250544≤4*(4:Nat)^i := Nat.le_trans
    (by decide +kernel : 76250544≤4*4^20)
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) I))
  omega

theorem h452LateNormalizeBillIndex (j t x : Nat) (J : 1≤j)
    (P : 48*4^(j+3+t)≤2*x+2) :
    6144*4^(j-1+t)≤x+1 := by
  have E : (48:Nat)*4^(j+3+t)=12288*4^(j-1+t) := by
    rw [show j+3+t=(j-1+t)+4 by omega,Nat.pow_add,
      show (4:Nat)^4=256 by decide,Nat.mul_comm (4^(j-1+t)),←Nat.mul_assoc]
  rw [E] at P
  omega


/-- Coordinate split at the actual mixed-to-strip output. The right
exposed prefix reads the fourteen fixed controls in reverse, plus r3;
the left deposits read h and the non-anchor initial part of W. -/
theorem h452LateStripControlLayout (U P D W : List Nat) (r3 h : Nat)
    (P0 : P.length=350) (D0 : D.length=14) (H : U=P++(r3-1)::(D++h::W)) :
    U[350]?.getD 0=r3-1 ∧
    (∀ i : Nat, i<14 → U[351+i]?.getD 0=D[i]?.getD 0) ∧
    U.drop 365=h::W ∧ U.drop 366=W := by
  subst U
  have P1 : 350=P.length := P0.symm
  have H0 : (P++(r3-1)::(D++h::W)).drop 350=(r3-1)::(D++h::W) := by
    rw [P1,List.drop_left]
  refine ⟨?_,?_,?_,?_⟩
  · rw [←List.head?_drop,H0]; rfl
  · intro i I
    rw [List.getElem?_append_right (by omega),P0,show 351+i-350=i+1 by omega,
      List.getElem?_cons_succ,List.getElem?_append_left (by omega)]
  · rw [show (365:Nat)=350+15 by decide,←List.drop_drop,H0]
    change (D++h::W).drop 14=h::W
    rw [←D0,List.drop_left]
  · rw [show (366:Nat)=350+16 by decide,←List.drop_drop,H0]
    change (D++h::W).drop 15=W
    rw [show (15:Nat)=D.length+1 by omega,←List.drop_drop,List.drop_left]
    rfl

theorem h452LateFrontBudgetUniform (j r0 r1 r2 : Nat) (J : 1≤j)
    (P0 : 48*4^j≤2*r0+2) (P1 : 48*4^(j+1)≤2*r1+2)
    (P2 : 48*4^(j+2)≤2*r2+2) :
    (192*4^(j-1)-4)+2≤2*r0 ∧
    (192*4^(j-1)-4)*4+2≤2*r1-12 ∧
    (192*4^(j-1)-4)*16+2≤2*r2-60 := by
  have F : (4:Nat)^j=4^(j-1)*4 := by
    calc
      _ = 4^((j-1)+1) := congrArg (fun n : Nat => (4:Nat)^n) (by omega)
      _ = _ := Nat.pow_succ 4 _
  rw [Nat.pow_succ,F] at P1
  rw [Nat.pow_add (4:Nat) j 2,show (4:Nat)^2=16 by decide,F] at P2
  rw [F] at P0
  have B : 1≤(4:Nat)^(j-1) := Nat.one_le_pow _ _ (by decide)
  omega

#print axioms h452LateStripControlLayout
#print axioms h452LateFrontBudgetUniform
#print axioms h452LateNewRawOf18Quarters
#print axioms h452LateDeepPreimage18
#print axioms h452LateNormalizeBillIndex
#print axioms h452LateHeadReads
#print axioms h452LateDepositAndAnchors
#print axioms h452LateTailGeometry
end BB6.H452
