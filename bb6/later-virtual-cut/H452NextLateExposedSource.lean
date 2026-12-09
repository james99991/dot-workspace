import H452NextLateZeroSource
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def H452StripExposedReads (j : Nat) (A U : List Nat) : Prop :=
  ∀ i : Nat, i<15 → 2*U[364-i]?.getD 0+2=A[j+i]?.getD 0-4*4^(j+i)-1

theorem h452StripExposedSource (j x : Nat) (A U P C W : List Nat)
    (LP : P.length=350) (LC : C.length=14) (L : U=P++(x::(C.reverse.map (·-1)++W)))
    (CP : ∀ m∈C, 1≤m)
    (CRead : ∀ i : Nat, i<14 → 2*C[i]?.getD 0=A[j+i]?.getD 0-4*4^(j+i)-1)
    (X : x=(A[j+14]?.getD 0-4*4^(j+14)-3)/2)
    (XP : 4*4^(j+14)+3≤A[j+14]?.getD 0)
    (XO : A[j+14]?.getD 0%2=1) :
    H452StripExposedReads j A U := by
  intro i I
  rw [L,List.getElem?_append_right (by omega),LP]
  by_cases B : i=14
  · subst i
    simp only [Nat.reduceSub,List.getElem?_cons_zero,Option.getD_some]
    have V : (4*4^(j+14):Nat)%2=0 := by omega
    omega
  · have K : 364-i-350=(13-i)+1 := by omega
    rw [K,List.getElem?_cons_succ]
    have H : 13-i < (C.reverse.map (·-1)).length := by simp [LC]; omega
    rw [List.getElem?_append_left H,List.getElem?_eq_getElem H,Option.getD_some,
      List.getElem_map,List.getElem_reverse]
    have E : C.length-1-(13-i)=i := by omega
    have XRead := CRead i (by omega)
    rw [List.getElem?_eq_getElem (by omega : i<C.length),Option.getD_some] at XRead
    have Pos : 1≤C[i]'(by omega) := CP _ (List.getElem_mem (by omega))
    simp only [E]
    have B0 : 2*(C[i]'(by omega)-1)+2=2*C[i]'(by omega) := by omega
    rw [B0]
    simpa only [
      Pos] using XRead

theorem h452StripExposedSourceSharp (j : Nat) (A U : List Nat)
    (TR : H452StripExposedReads j A U) (i : Nat) (I : i<15) :
    48*4^(j+i)≤2*U[364-i]?.getD 0+2 ↔ 52*4^(j+i)+1≤A[j+i]?.getD 0 := by
  rw [TR i I]
  have Pos : 1≤(4:Nat)^(j+i) := Nat.one_le_pow _ _ (by decide)
  omega

#print axioms h452StripExposedSource
#print axioms h452StripExposedSourceSharp
end BB6.H452
