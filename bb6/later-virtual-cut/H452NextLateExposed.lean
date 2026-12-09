import H452NextLatePacking
import H452NextLateLeadReads
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The order and offsets match the actual gap output, including the
separately written last width v17. -/
theorem h452LateStartupGapRotation (r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 : Nat) (i : Nat) (I : i<12) :
    ([2*(r3+2147483551)+1,
       2*(r5+2147483263)+1,
       2*(r7+2147482111)+1,
       2*(r9+2147477503)+1,
       2*(r11+2147459071)+1,
       2*(r13+2147385343)+1,
       2*(r15+2147090431)+1,
       2*(r17+2145910783)+1,
       2*(r19+2141192191)+1,
       2*(r21+2122317823)+1,
       2*(r23+2046820351)+1,
       2*(r25+1744830463)+1] : List Nat)[i]?.getD 0 =
    ([2*r3+4294967295,
       2*r5+4294967295,
       2*r7+4294967295,
       2*r9+4294967295,
       2*r11+4294967295,
       2*r13+4294967295,
       2*r15+4294967295,
       2*r17+4294967295,
       2*r19+4294967295,
       2*r21+4294967295,
       2*r23+4294967295,
       2*r25+4294967295] : List Nat)[i]?.getD 0 - 192*4^i := by
  have K : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases K with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] <;> omega

/-- Certify all exposed right widths in one operation. Each startup
width is read in its original left-to-right order before rotation;
the older 348 widths are reused without a second magnitude check. -/
theorem h452LateAllExposed (j : Nat) (U V R : List Nat)
    (J : 1≤j) (LU : 366≤U.length) (LV : V.length=15)
    (RN : R≠[]) (K : ClockBudget ((192*4^(j-1)-4)*4^15) R)
    (Odd : ∀ (i : Nat) (I : i<V.length), V[i]%2=1)
    (Exact : ∀ (i : Nat) (I : i<15),
      V[i]?.getD 0+1=2*U[364-i]'(by omega)+4-4*4^i)
    (Fund : ∀ (i : Nat) (I : i<15), 48*4^(j+i)≤2*U[364-i]'(by omega)+2) :
    ClockBudget (192*4^(j-1)-4) (V++R) := by
  apply h452LateClockBudgetAppend _ _ _ RN (by rwa [LV])
  intro i I
  refine ⟨Odd i I,?_⟩
  have F := (h452LateExposedCreditExact j i (U[364-i]'(by omega)) J).2 (Fund i (by omega))
  have C := Exact i (by omega)
  simp only [List.getElem?_eq_getElem I,Option.getD_some] at C
  omega

theorem h452LateMovedPhysicalRead (i W slot : Nat)
    (P : 192*4^i≤W) (Read : W=2*slot+3-64*4^i) :
    W-192*4^i+1=2*slot+4-4*4^(i+3) := by
  rw [Nat.pow_add (4:Nat) i 3,show (4:Nat)^3=64 by decide]
  omega

#print axioms h452LateMovedPhysicalRead
#print axioms h452LateStartupGapRotation
#print axioms h452LateAllExposed

/-- Join the three direct strip reads and twelve exact startup reads.
The arithmetic applies to the actual right vector once the named
startup controls are carried through the bank and gap witnesses. -/
theorem h452LateStartupExposesAll (U : List Nat)
    (v11 v12 v13 r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 : Nat) (LU : 366≤U.length)
    (P0 : 2*v13+2=2*U[364]'(by omega))
    (P1 : 2*v12+2=2*U[363]'(by omega)-12)
    (P2 : 2*v11+2=2*U[362]'(by omega)-60)
    (Src : ∀ (i : Nat) (I : i<12),
      ([2*r3+4294967295,
       2*r5+4294967295,
       2*r7+4294967295,
       2*r9+4294967295,
       2*r11+4294967295,
       2*r13+4294967295,
       2*r15+4294967295,
       2*r17+4294967295,
       2*r19+4294967295,
       2*r21+4294967295,
       2*r23+4294967295,
       2*r25+4294967295] : List Nat)[i]?.getD 0=2*U[361-i]'(by omega)+3-64*4^i) :
    let V : List Nat :=
      (2*v13+1)::(2*v12+1)::(2*v11+1)::[2*(r3+2147483551)+1,
       2*(r5+2147483263)+1,
       2*(r7+2147482111)+1,
       2*(r9+2147477503)+1,
       2*(r11+2147459071)+1,
       2*(r13+2147385343)+1,
       2*(r15+2147090431)+1,
       2*(r17+2145910783)+1,
       2*(r19+2141192191)+1,
       2*(r21+2122317823)+1,
       2*(r23+2046820351)+1,
       2*(r25+1744830463)+1]
    ∀ (i : Nat) (I : i<15), V[i]?.getD 0+1=2*U[364-i]'(by omega)+4-4*4^i := by
  intro V i I
  rcases i with _ | _ | _ | i
  · simp only [V,List.getElem?_cons_zero,Option.getD_some,Nat.sub_zero,Nat.pow_zero]
    omega
  · simp only [V,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
      show (364:Nat)-1=363 by decide]
    omega
  · simp only [V,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
      show (364:Nat)-2=362 by decide]
    omega
  · simp only [V,List.getElem?_cons_succ]
    have K := h452LateStartupGapRotation r3 r5 r7 r9 r11 r13 r15 r17 r19 r21 r23 r25 i (by omega)
    have S := Src i (by omega)
    have Pay : 192*4^i≤([2*r3+4294967295 , 2*r5+4294967295 , 2*r7+4294967295 , 2*r9+4294967295 , 2*r11+4294967295 , 2*r13+4294967295 , 2*r15+4294967295 , 2*r17+4294967295 , 2*r19+4294967295 , 2*r21+4294967295 , 2*r23+4294967295 , 2*r25+4294967295] : List Nat)[i]?.getD 0 := by
      have Cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
      rcases Cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] <;> omega
    rw [K]
    have Eq : 364-(i+1+1+1)=361-i := by omega
    simp only [Eq]
    exact h452LateMovedPhysicalRead i _ _ Pay S

#print axioms h452LateStartupExposesAll
end BB6.H452
