import H452SymbolicAcc
import Lean.Data.Json
open Lean
open BB6.H452 BB6.H452.Symbolic

private def field (j : Json) (name : String) : Except String Json :=
  j.getObjVal? name
private def atom (j : Json) : Except String (String × Nat × List Nat) := do
  let t ← (←field j "tag").getStr?
  let w ← (←field j "base").getStr?
  let some b := w.toNat? | throw "invalid width"
  let a ← (←field j "tags").getArr?
  let ts ← a.toList.mapM Json.getNat?
  pure (t,b,ts)
private def leftAtom (j : Json) : Except String (Cell TokL) := do
  let (t,w,ts) ← atom j
  match t with
  | "W" => pure (.W,w,ts)
  | "O" => pure (.O,w,ts)
  | "Z" => pure (.Z,w,ts)
  | _ => throw "invalid left token"
private def rightAtom (j : Json) : Except String (Cell TokR) := do
  let (t,w,ts) ← atom j
  match t with
  | "W" => pure (.W,w,ts)
  | "O" => pure (.O,w,ts)
  | "Z" => pure (.Z,w,ts)
  | _ => throw "invalid right token"
private def frame (j : Json) : Except String SymConfig := do
  let m ← (←field j "mode").getStr?
  let q ← match m with
    | "mAR" => pure .mAR
    | "mBR" => pure .mBR
    | "mCL" => pure .mCL
    | "mEL" => pure .mEL
    | "mFL" => pure .mFL
    | _ => throw "invalid mode"
  let l ← (←(←field j "left").getArr?).toList.mapM leftAtom
  let r ← (←(←field j "right").getArr?).toList.mapM rightAtom
  pure ⟨q,l,r⟩
private def batch (j : Json) : Except String (SymConfig × SymConfig × List Bool × Nat) := do
  let start ← frame (←field j "start")
  let stop ← frame (←field j "stop")
  let flags ← (←field j "schedule").getStr?
  let schedule ← flags.toList.mapM fun c => match c with
    | '0' => pure false
    | '1' => pure true
    | _ => throw "invalid flag"
  let t ← (←field j "elapsed").getStr?
  let some n := t.toNat? | throw "invalid clock"
  pure (start,stop,schedule,n)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "provide fixture path")
  let json ← IO.FS.readFile file
  let (start,stop,schedule,n) ← match (Json.parse json).bind batch with
    | .ok u => pure u
    | .error msg => throw (IO.userError msg)
  let some (k,out) := replayAcc schedule start 0
    | throw (IO.userError "symbolic checker rejected the chosen schedule")
  if k == n && decide (out=stop) then
    IO.println s!"{schedule.length} counted calls; matching output and clock {k}"
  else throw (IO.userError "symbolic output or clock differed")
