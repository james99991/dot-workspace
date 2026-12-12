import F368CanonicalPath
import F368AuthenticAllowed

/- Exact stop-or-positive-return classification. The input Boolean
runs on the virtual bank derived from the physical right scan, not
on a fixed window or a simulated blank prefix. -/
namespace BB6.F368.ClassifiedEpisode
open BB6.F368.TwoSweep
open BB6.F368.ReverseSweep
open BB6.F368.BufferedStep
open BB6.F368.BufferedWire
open BB6.F368.SymbolicPath
open BB6.F368.SymbolicOuter (virtual)
open BB6.F368.CanonicalPath
open BB6.F368.PhysicalPath (rightInput rightInputSide normalizedDatum splitSnoc)
open BB6.F368.RightLanguage (Lang)

def bankState (x : Bool) (ell vs : List Bool) : State :=
  (run .start (ReverseSweep.bank x vs++ell++List.replicate 12 false)).1

theorem classifiedPhysicalPaths (x v : Bool) (ell vs ts : List Bool)
    (pr : Prefix101 (pre (inputRight vs v ts) zeroSide))
    (hr : Lang (pre (inputRight vs v ts) zeroSide)) :
    (bankState x ell vs=.halt ∧ ∃ n J K, 0<n ∧ zrun n (a x (pre ell zeroSide) (pre (inputRight vs v ts) zeroSide))=
      some (d1 J K)) ∨
    (bankState x ell vs=.copy ∧ ∃ (n : Nat) (h : Bool) (lo ro : List Bool), 0<n ∧
      zrun n (a x (pre ell zeroSide) (pre (inputRight vs v ts) zeroSide))=
        some (a h (pre lo zeroSide) (pre ro zeroSide)) ∧
      sees (encode x ell (inputRight vs v ts)) (encode h lo ro) ∧
      Lang (pre ro zeroSide) ∧ Prefix101 (pre ro zeroSide)) := by
  rw [inputSide] at pr hr
  obtain ⟨vb,ds,T,cs,c,A,B,_,Z,E,M,Frame⟩ := wireLiteral x ell (rightInput vs v ts) pr hr
  rw [rightInputSide] at A
  obtain ⟨eq,S⟩ := alignment A
  obtain ⟨dv,vv⟩ := splitSnoc eq
  subst ds
  subst vb
  subst T
  have nz : 0<2*(vs.length+1)+(if v then 2 else 4)+3+c.clock := by omega
  rw [←inputSide] at Z
  cases c with
  | openRun k t p w =>
    have N : (run State.start (ReverseSweep.bank x vs++ell++List.replicate 12 false)).1=.active t p :=
      congrArg Prod.fst M
    rw [N] at E
    rcases E with H|H <;> contradiction
  | stopRun k l wr => exact Or.inl ⟨M,_,_,_,nz,Z⟩
  | doneRun k h lo wr =>
    have W : run .start (ReverseSweep.bank x vs++ell++List.replicate 12 false)=
        (.copy,bits wr++[2,bit h]++bits lo) := M
    have e : ReverseSweep.bank x vs = virtuals vs.reverse++virtual x := rfl
    rw [e] at W
    obtain ⟨nonempty,last⟩ := normalizedDatum _ _ _ pr
    refine Or.inr ⟨congrArg Prod.fst M,_,h,lo,outputRight v ts wr,nz,?_,pathsFromBank _ _ _ _ _ _ _ _ nonempty last W,?_⟩
    · rw [outputSide]
      exact Z
    · rw [outputSide]
      exact Frame

#print axioms classifiedPhysicalPaths
end BB6.F368.ClassifiedEpisode
