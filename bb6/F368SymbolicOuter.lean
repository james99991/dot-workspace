import F368BufferedWire
import F368FiniteProduct

/- Symbolic transcription of the packed model. Only good wire
states have certified transitions; malformed neutral prefixes
and D1 halts are not successful transducer paths. -/
namespace BB6.F368.SymbolicOuter
open BB6.F368.BufferedWire
open BB6.F368.FiniteProduct

inductive Outer where
  | far
  | datum (count : Nat) (last : Bool) (w : State)
  | starter (count : Nat) (last : Bool) (w : State)
  | head (w : State)
  | left (w : State)
  deriving DecidableEq, Repr

def useful (s : State) : Bool :=
  match s with
  | .halt | .bad => false
  | _ => true

def glue (v : State × List Nat) (s : State → Outer) : List (Outer × List Nat) :=
  if useful v.1 then [(s v.1,v.2)] else []

def virtual (fuel : Bool) : List Bool := [false,!fuel]

def advance : Outer → Nat → List (Outer × List Nat)
  | .far, 0 => [(.far,[0]),(.datum 0 false .start,[0])]
  | .far, 1 => [(.far,[1])]
  | .datum n last w, 2 => if n=2 ∧ last=false then [(.head w,[])] else []
  | .datum n _ w, b =>
    if b<2 then
      let v := b=1
      let payload : Bool := decide v
      let rd := if n=0 then (w,[]) else run w (virtual payload)
      glue rd (.starter (min (n+1) 2) payload)
    else []
  | .starter n last w, 1 => [(.datum n last w,[])]
  | .head w, b => if b<2 then glue (run w (virtual (b==1))) .left else []
  | .left w, b => if b<2 then glue (step w (b==1)) .left else []
  | _,_ => []

def finish : Outer → Option (List Nat)
  | .left w =>
    let r := run w (List.replicate 12 false)
    if r.1=.copy then some r.2 else none
  | _ => none

inductive Path : Outer → List Nat → List Nat → Outer → Prop
  | nil (s : Outer) : Path s [] [] s
  | cons {s t u : Outer} {b : Nat} {w ins outs : List Nat} :
      (t,w)∈advance s b → Path t ins outs u → Path s (b::ins) (w++outs) u

theorem Path.append {s t u : Outer} {ins outs more further : List Nat}
    (H : Path s ins outs t) (K : Path t more further u) :
    Path s (ins++more) (outs++further) u := by
  induction H with
  | nil => exact K
  | cons E _ ih => simpa only [List.cons_append,List.append_assoc] using Path.cons E (ih K)

def HasEdge (m : Model) (decode : Array (Option Outer))
    (i b : Nat) (e : Outer×List Nat) : Bool :=
  (m.edges.getD i []).any fun z =>
    decide (z.input=b ∧ z.output=e.2 ∧ decode.getD z.next none=some e.1)

def rowOK (m : Model) (decode : Array (Option Outer)) (i : Nat) : Bool :=
  match decode.getD i none with
  | none => true
  | some s =>
    (match finish s with
      | none => true
      | some w => decide (m.exits.getD i none=some w)) &&
    [0,1,2].all fun b => (advance s b).all (HasEdge m decode i b)

def AllRows (m : Model) (decode : Array (Option Outer)) : Prop :=
  ∀ i, i<decode.size → rowOK m decode i=true

theorem zBit {b : Nat} {s t : Outer} {w : List Nat} (h : (t,w)∈advance s b) : b∈[0,1,2] := by
  by_cases B : b≤2
  · simp
    omega
  · have K : b=b-3+3 := by omega
    rw [K] at h
    have N : ¬b-3+3<2 := by omega
    cases s <;> simp [advance,N] at h

theorem numericEdge {m : Model} {decode : Array (Option Outer)} (H : AllRows m decode)
    {i b : Nat} {s t : Outer} {w : List Nat}
    (ds : decode.getD i none=some s) (h : (t,w)∈advance s b) :
    ∃ e, e∈m.edges.getD i [] ∧ e.input=b ∧ e.output=w ∧ decode.getD e.next none=some t := by
  have B : i<decode.size := by
    by_cases V : i<decode.size
    · exact V
    · simp [Array.getD,V] at ds
  have K := H i B
  unfold rowOK at K
  rw [ds] at K
  have E := List.all_eq_true.mp (Bool.and_eq_true_iff.mp K).2 b (zBit h)
  simpa only [HasEdge,List.any_eq_true,decide_eq_true_eq] using List.all_eq_true.mp E (t,w) h

theorem numericFinish {m : Model} {decode : Array (Option Outer)} (H : AllRows m decode)
    {i : Nat} {s : Outer} {w : List Nat}
    (ds : decode.getD i none=some s) (f : finish s=some w) :
    m.exits.getD i none=some w := by
  have B : i<decode.size := by
    by_cases V : i<decode.size
    · exact V
    · simp [Array.getD,V] at ds
  have K := H i B
  unfold rowOK at K
  rw [ds] at K
  simp only [f] at K
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp K).1

theorem numericPath {m : Model} {decode : Array (Option Outer)} (H : AllRows m decode)
    {i : Nat} {s t : Outer} {ins outs : List Nat}
    (ds : decode.getD i none=some s) (h : Path s ins outs t) :
    ∃ j, decode.getD j none=some t ∧ Follows m i ins outs j := by
  induction h generalizing i with
  | nil s => exact ⟨i,ds,Follows.nil _⟩
  | cons E rest ih =>
    obtain ⟨e,mem,input,output,decodeE⟩ := numericEdge H ds E
    obtain ⟨j,J,K⟩ := ih decodeE
    refine ⟨j,J,?_⟩
    rw [←input,←output]
    exact .cons mem K

#print axioms numericPath
#print axioms numericFinish
end BB6.F368.SymbolicOuter
