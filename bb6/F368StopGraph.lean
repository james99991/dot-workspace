import F368StopRecognizer
import Lean.Data.Json
import F368CompactProduct

/- The stop graph is computed from the checked symbolic transition
function. A finite search on this graph is separate from the
blank-reachable-language obligation. -/
namespace BB6.F368.StopGraph
open BB6.F368.SymbolicOuter (Outer)
open BB6.F368.CanonicalPath (Root)
open BB6.F368.BufferedStep (Top Pending)
open BB6.F368.BufferedWire (State)
open BB6.F368.StopRecognizer
open Lean (toJson)

def states : List Outer := [
  Outer.far,
  Outer.datum 0 false (State.start),
  Outer.starter 1 false (State.start),
  Outer.starter 1 true (State.start),
  Outer.datum 1 false (State.start),
  Outer.datum 1 true (State.start),
  Outer.starter 2 false (State.zo),
  Outer.datum 2 false (State.zo),
  Outer.starter 2 false (State.active (Top.p) (Pending.o)),
  Outer.starter 2 true (State.active (Top.p) (Pending.z)),
  Outer.head (State.zo),
  Outer.datum 2 false (State.active (Top.p) (Pending.o)),
  Outer.datum 2 true (State.active (Top.p) (Pending.z)),
  Outer.left (State.active (Top.p) (Pending.o)),
  Outer.left (State.active (Top.p) (Pending.z)),
  Outer.starter 2 false (State.active (Top.q) (Pending.e)),
  Outer.starter 2 true (State.active (Top.q) (Pending.e)),
  Outer.head (State.active (Top.p) (Pending.o)),
  Outer.starter 2 false (State.active (Top.p) (Pending.z)),
  Outer.starter 2 true (State.active (Top.p) (Pending.o)),
  Outer.left (State.active (Top.p) (Pending.oz)),
  Outer.left (State.copy),
  Outer.left (State.active (Top.p) (Pending.zz)),
  Outer.left (State.active (Top.p) (Pending.zo)),
  Outer.datum 2 false (State.active (Top.q) (Pending.e)),
  Outer.datum 2 true (State.active (Top.q) (Pending.e)),
  Outer.left (State.active (Top.q) (Pending.e)),
  Outer.datum 2 false (State.active (Top.p) (Pending.z)),
  Outer.datum 2 true (State.active (Top.p) (Pending.o)),
  Outer.left (State.active (Top.p) (Pending.e)),
  Outer.left (State.halt),
  Outer.starter 2 false (State.active (Top.q) (Pending.zo)),
  Outer.starter 2 true (State.active (Top.q) (Pending.zz)),
  Outer.head (State.active (Top.q) (Pending.e)),
  Outer.left (State.active (Top.q) (Pending.z)),
  Outer.left (State.active (Top.q) (Pending.o)),
  Outer.head (State.active (Top.p) (Pending.z)),
  Outer.datum 2 false (State.active (Top.q) (Pending.zo)),
  Outer.datum 2 true (State.active (Top.q) (Pending.zz)),
  Outer.left (State.active (Top.q) (Pending.zo)),
  Outer.left (State.active (Top.q) (Pending.zz)),
  Outer.left (State.active (Top.q) (Pending.oz)),
  Outer.head (State.active (Top.q) (Pending.zo)),
  Outer.starter 2 false (State.copy),
  Outer.starter 2 true (State.copy),
  Outer.left (State.active (Top.s) (Pending.e)),
  Outer.datum 2 false (State.copy),
  Outer.datum 2 true (State.copy),
  Outer.left (State.active (Top.s) (Pending.z)),
  Outer.left (State.active (Top.s) (Pending.o)),
  Outer.head (State.copy),
  Outer.left (State.active (Top.s) (Pending.zz)),
  Outer.left (State.active (Top.s) (Pending.zo)),
  Outer.left (State.active (Top.s) (Pending.oz))]

def covers : Bool :=
  states.all fun s => [0,1,2].all fun b =>
    (advance s b).all fun p => decide (p.1∈states)

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000 in
theorem coversOK : covers=true := by decide

theorem statesStep {s t : Outer} {b : Nat} {w : List Nat}
    (S : s∈states) (B : b∈[0,1,2]) (P : (t,w)∈advance s b) : t∈states := by
  have K := List.all_eq_true.mp coversOK s S
  have L := List.all_eq_true.mp K b B
  exact of_decide_eq_true (List.all_eq_true.mp L (t,w) P)

theorem statesRoot (i : Root) : i.state∈states := by cases i <;> decide

def idx (s : Outer) : Nat := states.idxOf s
def jump (s : Outer) (b : Nat) : List Nat := (advance s b).map (fun p => idx p.1)

def graphJson : Lean.Json :=
  Lean.Json.mkObj [
    ("roots",toJson ([Root.explicit,.delimiter0,.data0].map fun i => idx i.state)),
    ("t",toJson (states.map fun s => [0,1,2].map (jump s))),
    ("a",toJson (states.map stopping))]

open BB6.F368.CompactProduct (CompactDFA)

/-- Abstract certificate interface. A checked finite relation between
recognizer states and invariant-DFA states proves disjointness. -/
theorem avoidsRecognizer (d : CompactDFA) (rel : Outer → Nat → Prop)
    (initial : ∀ i : Root, rel i.state 0)
    (move : ∀ {s t b w q}, rel s q → (t,w)∈advance s b → rel t (d.next q b))
    (reject : ∀ {s q}, rel s q → stopping s=true → d.accept q=false)
    {u : List Nat} (accepted : d.accept (d.read 0 u)=true) :
    ¬ recognizesStop u := by
  intro H
  obtain ⟨i,s,w,P,S⟩ := H
  have follow : ∀ {r t ins outs}, Path r ins outs t →
      ∀ q, rel r q → rel t (d.read q ins) := by
    intro r t ins outs H
    induction H with
    | nil => exact fun _ R => R
    | cons E _ ih => exact fun _ R => ih _ (move R E)
  have rejected := reject (follow P _ (initial i)) S
  rw [accepted] at rejected
  contradiction

#print axioms avoidsRecognizer
#print axioms statesStep
end BB6.F368.StopGraph
