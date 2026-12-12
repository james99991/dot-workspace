import F368StopGraph

/- Adapter for the existing verified finite-product checker. The stop
recognizer copies input to output and has a successful edge terminator
exactly at a stop-accepting state. -/
namespace BB6.F368.StopGraphProduct
open BB6.F368.SymbolicOuter (Outer)
open BB6.F368.CanonicalPath (Root)
open BB6.F368.StopRecognizer
open BB6.F368.StopGraph
open BB6.F368.FiniteProduct (Edge Model Follows)
open BB6.F368.CompactProduct

def translated (s : Outer) (b : Nat) : List Edge :=
  (advance s b).map (fun p => ⟨b,[b],idx p.1⟩)

def numeric (s : Outer) : List Edge := [0,1,2].flatMap (translated s)

def finish (s : Outer) : Option (List Nat) := if stopping s then some [] else none

def model : Model := ⟨[Root.explicit,.delimiter0,.data0].map (fun i => (idx i.state,[])),
  (states.map numeric).toArray,(states.map finish).toArray⟩

private theorem alphaEdge {s t : Outer} {b : Nat} {w : List Nat}
    (E : (t,w)∈advance s b) : b∈[0,1,2] := by
  by_cases h : b∈[0,1,2]
  · exact h
  · have K : 3≤b := by simp at h; omega
    obtain ⟨n,rfl⟩ : ∃ n, b=n+3 := ⟨b-3,by omega⟩
    cases s <;> simp [advance,show ¬ n+3<2 by omega] at E

private theorem decoded {s : Outer} (S : s∈states) (I : idx s<states.length) :
    states[idx s]'I=s := by
  unfold idx
  exact List.getElem_idxOf _

private theorem edge {s t : Outer} {b : Nat} {w : List Nat}
    (S : s∈states) (E : (t,w)∈advance s b) :
    (⟨b,[b],idx t⟩ : Edge)∈model.edges.getD (idx s) [] := by
  have B := alphaEdge E
  have H := List.idxOf_lt_length_of_mem S
  unfold model
  change _ ∈ ((states.map numeric).toArray.getD (idx s) [])
  rw [Array.getD_eq_getD_getElem?,getElem?_pos _ _ (by simpa [idx] using H),Option.getD_some]
  simp only [List.getElem_toArray,List.getElem_map]
  rw [decoded S (by simpa [idx] using H)]
  exact List.mem_flatMap.mpr ⟨b,B,List.mem_map.mpr ⟨(t,w),E,rfl⟩⟩

private theorem exit {s : Outer} (S : s∈states) (H : stopping s=true) :
    model.exits.getD (idx s) none=some [] := by
  have L := List.idxOf_lt_length_of_mem S
  change (states.map finish).toArray.getD (idx s) none=some []
  rw [Array.getD_eq_getD_getElem?,getElem?_pos _ _ (by simpa [idx] using L),Option.getD_some]
  simp only [List.getElem_toArray,List.getElem_map]
  rw [decoded S (by simpa [idx] using L)]
  simp [finish,H]

theorem path {s t : Outer} {ins outs : List Nat}
    (P : Path s ins outs t) (S : s∈states) :
    Follows model (idx s) ins ins (idx t) ∧ t∈states := by
  induction P with
  | nil => exact ⟨.nil _,S⟩
  | cons E _ ih =>
    obtain ⟨F,T⟩ := ih (statesStep S (alphaEdge E) E)
    exact ⟨Follows.cons (edge S E) F,T⟩

theorem certificate {input shape : CompactDFA} {rows : Rows} {roots : List Nat}
    (C : prunedCheck input shape model rows roots=true)
    (sink : ∀ b∈[0,1,2], input.next 1 b=1)
    (reject : input.accept 1=false)
    {w : List Nat} (alpha : ∀ b∈w,b∈[0,1,2])
    (accept : input.accept (input.read 0 w)=true)
    (fits : shape.accept (shape.read 0 w)=true) :
    ¬ recognizesStop w := by
  rintro ⟨i,s,out,P,H⟩
  obtain ⟨F,S⟩ := path P (statesRoot i)
  have I : (idx i.state,[])∈model.entries := by cases i <;> decide
  have N := prunedModelExclusion C sink reject I F (exit S H) alpha accept
  exact Bool.noConfusion (fits.symm.trans (by simpa using N))

#print axioms certificate
end BB6.F368.StopGraphProduct
