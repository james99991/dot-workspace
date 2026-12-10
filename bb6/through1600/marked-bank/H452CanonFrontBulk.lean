import H452Rooted2592SymbolicSeed
import Lean.Elab.Term
namespace BB6.H452.Symbolic
open Lean Elab Term in
elab "rawOld2298Data" : term => do
  let root := Name.num `_private.H452Rooted2592BandsAndHead 0
  return mkConst (Name.str (Name.str (Name.str root "BB6") "H452") "rawOld2298")

set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private abbrev rawOld := rawOld2298Data
private def frontDatum (v i : Nat) :=
  v-64*4^(799+i)+2-3074958752*4^i+1-(192*4^783-4)*4^(15+i)-146*(56*4^(800+i))-1
def rootFrontBulk : List Nat :=
    ((rawOld.drop 2).take 329).zipIdx.map (fun p => frontDatum p.1 p.2)
theorem rootFrontBulkEq :
    ((List.range' 800 329).map (fun i => rootedWidth i-1))=rootFrontBulk := by
  have E : rawOld.length=347 := by
    decide +kernel
  apply List.ext_getElem
  · simp [rootFrontBulk,E]
  · intro i L R
    have I : i<329 := by simpa using L
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul]
    have A : ¬800+i<785 := by omega
    have B : ¬800+i<800 := by omega
    have C : 800+i<1147 := by omega
    have D : i<344 := by omega
    rw [show rootedWidth (800+i)-1=frontDatum (rawOld[i+2]'(by change i+2 < rawOld.length; omega)) i from by
          simp only [rootedWidth,seedWidth,A,B,C,if_pos,if_neg,Nat.add_sub_cancel_left,
            h452Scale2592Front,h452LateBankPhysical,h452GapKnownWidth,D,frontDatum]
          rw [List.getElem?_eq_getElem (by change i+2 < rawOld.length; omega),Option.getD_some]
          rfl]
    simp only [rootFrontBulk,List.getElem_map,List.getElem_zipIdx,List.getElem_take,List.getElem_drop,
      Nat.zero_add,Nat.add_comm 2 i]
#print axioms rootFrontBulkEq
end BB6.H452.Symbolic
