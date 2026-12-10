import H452Rooted2592SymbolicSeed
import Lean.Elab.Term
namespace BB6.H452.Symbolic
open Lean Elab Term in
elab "protected2298Data" : term => do
  let root := Name.num `_private.H452Rooted2592BandsAndHead 0
  return mkConst (Name.str (Name.str (Name.str root "BB6") "H452") "protected2298")

open Lean Elab Term in
elab "rawNew2298Data" : term => do
  let root := Name.num `_private.H452Rooted2592BandsAndHead 0
  return mkConst (Name.str (Name.str (Name.str root "BB6") "H452") "rawNew2298")

set_option pp.maxSteps 50
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
theorem h452ProtectedFlat (i : Nat) (I : i<785) :
    rootedWidth i =
      (([2,2*3578762+46,2*209450218+178] ++ List.ofFn (fun j : Fin 783 =>
      (rawNew2298Data[j.val]?.getD 0)+3+44*4^(j.val+2)))[i+1]?.getD 0)
      - (17*4^(i+1)+146*(56*4^i)) := by
  simp only [rootedWidth,seedWidth,I,if_pos,h452Scale2592Protected]
  change ((protected2298Data).reverse[i+1]?.getD 0) -
      (17*4^(i+1)+146*(56*4^(i+1-1))) = _
  have E : (protected2298Data).reverse =
      [2,2*3578762+46,2*209450218+178] ++ List.ofFn (fun j : Fin 783 =>
      (rawNew2298Data[j.val]?.getD 0)+3+44*4^(j.val+2)) := by
    change (h452MarkedYoungWidths 784 209450218 3578762 rawNew2298Data).reverse = _
    rw [h452MarkedYoungWidths,List.reverse_reverse]
  rw [E,Nat.add_sub_cancel]
end BB6.H452.Symbolic
namespace BB6.H452.Symbolic
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private abbrev rawYoung := rawNew2298Data

def rootProtectedDeduct (d : Nat) := 17*4^d+146*(56*4^(d-1))
def rootProtectedBulk : List Nat :=
    [2*3578762+46-rootProtectedDeduct 1-1,2*209450218+178-rootProtectedDeduct 2-1] ++
    (rawYoung.take 783).zipIdx.map (fun (v,i) => v+3+44*4^(i+2)-rootProtectedDeduct (i+3)-1)

theorem rootProtectedBulkEq :
    ((List.range' 0 785).map (fun i => rootedWidth i-1))=rootProtectedBulk := by
  have E : rawYoung.length=796 := by
    decide +kernel
  apply List.ext_getElem
  · simp [rootProtectedBulk,E]
  · intro i L R
    have I : i<785 := by simpa using L
    simp only [List.getElem_map,List.getElem_range',Nat.zero_add,Nat.one_mul]
    rw [h452ProtectedFlat i I]
    by_cases J : i<2
    · have C : i=0 ∨ i=1 := by omega
      rcases C with rfl|rfl <;> rfl
    · let j := i-2
      have JJ : j<783 := by dsimp [j]; omega
      have S : i+1=3+j := by dsimp [j]; omega
      have T : i=2+j := by dsimp [j]; omega
      have M : (([2,2*3578762+46,2*209450218+178] ++ List.ofFn (fun k : Fin 783 =>
          (rawYoung[k.val]?.getD 0)+3+44*4^(k.val+2)))[i+1]?.getD 0) =
          (rawYoung[j]'(by omega))+3+44*4^(j+2) := by
        rw [S,List.getElem?_append_right (by simp)]
        simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.add_sub_cancel_left]
        rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using JJ),List.getElem_ofFn,Option.getD_some,
          List.getElem?_eq_getElem (by change j<rawYoung.length; omega),Option.getD_some]
      rw [M]
      rw [show rootProtectedBulk[i] =
          ((rawYoung.take 783).zipIdx.map (fun (v,k) => v+3+44*4^(k+2)-rootProtectedDeduct (k+3)-1))[j]'(by simp [E,JJ]) from by
              have HI : [2*3578762+46-rootProtectedDeduct 1-1,
                  2*209450218+178-rootProtectedDeduct 2-1].length ≤ i := by
                change 2≤i
                omega
              have K := List.getElem_append_right
                (as := [2*3578762+46-rootProtectedDeduct 1-1,
                  2*209450218+178-rootProtectedDeduct 2-1])
                (bs := ((rawYoung.take 783).zipIdx.map (fun (v,k) =>
                    v+3+44*4^(k+2)-rootProtectedDeduct (k+3)-1)))
                (i := i) HI (h₂ := R)
              exact K]
      simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_take,Nat.zero_add,rootProtectedDeduct]
      have N : j+3=i+1 := by omega
      rw [N,Nat.add_sub_cancel]
#print axioms rootProtectedBulkEq
end BB6.H452.Symbolic
