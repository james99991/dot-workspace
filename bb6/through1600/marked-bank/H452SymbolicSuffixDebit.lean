import H452SymbolicCore
import H452OrdinaryRetainedSpend

namespace BB6.H452.Symbolic

def storedBanks : SL → List Rail
  | [] => []
  | (.W,w,names)::tail => (w,names)::storedBanks tail
  | _::tail => storedBanks tail

def physicalBanks (env : Nat → Nat) (L : SL) : List Nat :=
  (storedBanks L).map fun (w,names) => w+bonus env names+1

/-- If the symbol list at an inherited depth is unchanged, its debit
is independent of the actual widths chosen for all those symbols. -/
theorem symbolicSuffixDebit (env : Nat → Nat) (q len : Nat) (L R : SL)
    (Reads : ∀ d, 1≤d → d≤len → ∃ a b names,
      (storedBanks L).reverse[d]? = some (a,names) ∧
      (storedBanks R).reverse[d]? = some (b,names) ∧ a=b+q*4^d) :
    DTwoSuffixSpent q len (physicalBanks env L) (physicalBanks env R) := by
  intro d Lo Hi
  obtain ⟨a,b,vs,A,B,C⟩ := Reads d Lo Hi
  let f := fun (r : Rail) => r.1+bonus env r.2+1
  have E : (physicalBanks env L).reverse[d]? = some (f (a,vs)) := by
    change ((storedBanks L).map f).reverse[d]?=_
    rw [←List.map_reverse,List.getElem?_map,A,Option.map_some]
  have F : (physicalBanks env R).reverse[d]? = some (f (b,vs)) := by
    change ((storedBanks R).map f).reverse[d]?=_
    rw [←List.map_reverse,List.getElem?_map,B,Option.map_some]
  refine ⟨_,_,E,F,?_⟩
  rw [Nat.pow_succ,show q*(4^d*4)=4*(q*4^d) by ac_rfl]
  dsimp only [f]
  omega

/-- The scan is linear. Starting after the final W2 avoids treating
the marker as one of the debited inherited widths. -/
def checkDebit (q : Nat) : Nat → Nat → List Rail → List Rail → Bool
  | 0,_,_,_ => true
  | n+1,d,(a,x)::A,(b,y)::B =>
      decide (x=y ∧ a=b+q*4^d) && checkDebit q n (d+1) A B
  | _+1,_,_,_ => false

private theorem checkDebitReads (q n d : Nat) (A B : List Rail)
    (H : checkDebit q n d A B=true) (i : Nat) (I : i<n) :
    ∃ a b xs, A[i]?=some (a,xs) ∧ B[i]?=some (b,xs) ∧ a=b+q*4^(d+i) := by
  induction n generalizing A B d i with
  | zero => omega
  | succ n ih =>
    cases A with
    | nil => simp [checkDebit] at H
    | cons h A =>
      cases B with
      | nil =>
        obtain ⟨a,x⟩ := h
        simp [checkDebit] at H
      | cons k B =>
        obtain ⟨a,x⟩ := h
        obtain ⟨b,y⟩ := k
        simp only [checkDebit,Bool.and_eq_true,decide_eq_true_eq] at H
        cases i with
        | zero =>
          obtain ⟨Eq,Num⟩ := H.1
          subst y
          exact ⟨a,b,x,rfl,rfl,Num⟩
        | succ i =>
          obtain ⟨u,v,z,HU,HV,Eq⟩ := ih (d+1) A B H.2 i (by omega)
          refine ⟨u,v,z,HU,HV,?_⟩
          simpa only [show d+1+i=d+(i+1) by omega] using Eq

theorem symbolicSuffixDebitOfCheck (env : Nat → Nat) (q len : Nat) (L R : SL)
    (H : checkDebit q len 1 (storedBanks L).reverse.tail (storedBanks R).reverse.tail=true) :
    DTwoSuffixSpent q len (physicalBanks env L) (physicalBanks env R) := by
  apply symbolicSuffixDebit
  intro d Lo Hi
  let i := d-1
  have K : 1+i=d := by dsimp [i]; omega
  have P : i<len := by dsimp [i]; omega
  obtain ⟨a,b,vs,A,B,C⟩ := checkDebitReads q len 1 _ _ H i P
  rw [List.getElem?_tail] at A B
  have Eq : i+1=d := by omega
  rw [Eq] at A B
  rw [K] at C
  exact ⟨a,b,vs,A,B,C⟩

#print axioms symbolicSuffixDebitOfCheck
#print axioms symbolicSuffixDebit
end BB6.H452.Symbolic
