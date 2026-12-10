import H452SymbolicCore

namespace BB6.H452.Symbolic

def symbolicStack : List Rail → SL → SL
  | [], t => t
  | (w,vs)::r,t => (.W,w,vs)::(.Z,1,[])::symbolicStack r t

@[simp] theorem evalSymbolicStack (env) (R : List Rail) (T : SL) :
    evalL env (symbolicStack R T)=passWidthStack
      (R.map (fun x => x.1+bonus env x.2)) (evalL env T) := by
  induction R with
  | nil => rfl
  | cons h r ih =>
    obtain ⟨w,vs⟩ := h
    change (.W,w+bonus env vs)::(.Z,1)::evalL env (symbolicStack r T)=_
    rw [ih]
    rfl

def storedDepths (m : Nat) (width : Nat → Nat) (names : Nat → List Nat) : List Rail :=
  (List.range m).map fun i => (width i-1,names i)

def donorFrame (N h : Nat) (R : List Rail) : SymConfig :=
  ⟨.mEL,(.O,2,[])::(.W,h-1,[])::(.Z,1,[])::
    symbolicStack R.reverse [(.W,1,[]),(.O,1,[])],
    [(.W,1,[]),(.O,1,[]),(.W,N-1,[]),(.O,1,[]),(.W,9,[])]⟩

/-- Extensional bridge from right-indexed numerical certificates to
the literal symbolic tape required by the repair interpreter. -/
theorem matchDonor (p : DTwoArithmetic) (env : Nat → Nat)
    (m : Nat) (width : Nat → Nat) (names : Nat → List Nat)
    (Len : p.tailWidths.length=m)
    (Values : ∀ i, i<m → p.tailWidths.reverse[i]?.getD 0 = width i+bonus env (names i))
    (Positive : ∀ i, i<m → names i≠[] → 1≤width i) :
    interp env (donorFrame p.N p.head (storedDepths m width names))=p.config := by
  let add := fun w : Rail => w.1+bonus env w.2
  have E : (storedDepths m width names).map add = p.tailWidths.reverse.map (·-1) := by
    apply List.ext_getElem
    · simp [storedDepths,Len]
    · intro i A B
      have I : i<m := by simpa [storedDepths] using A
      have K := Values i I
      have J : i<p.tailWidths.reverse.length := by simpa only [List.length_reverse,Len] using I
      rw [List.getElem?_eq_getElem J,Option.getD_some] at K
      simp only [storedDepths,List.getElem_map,List.getElem_range,add]
      by_cases W : names i=[]
      · rw [W,bonus_nil,Nat.add_zero] at K ⊢
        rw [K]
      · have P := Positive i I W
        omega
  have E' : (storedDepths m width names).reverse.map add=p.tailWidths.map (·-1) := by
    rw [List.map_reverse,E,List.map_reverse,List.reverse_reverse]
  simp only [interp,donorFrame,evalL_O,evalL_Z,evalL_W,evalSymbolicStack,evalR_O,evalR_W,
    evalR_nil,evalL_nil,bonus_nil,Nat.add_zero]
  unfold DTwoArithmetic.config dTwoLogical
  rw [E']
  rfl

#print axioms matchDonor
end BB6.H452.Symbolic
