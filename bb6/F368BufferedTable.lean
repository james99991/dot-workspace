import F368SymbolicOuter
import F368FatalProductCertificate

namespace BB6.F368.BufferedTable
open BB6.F368.SymbolicOuter
open BB6.F368.FiniteProduct
open BB6.F368.FatalProductCertificate

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def decode : Array (Option Outer) := #[some .far,some (.datum 0 false .start),some (.starter 1 false .start),some (.starter 1 true .start),some (.datum 1 false .start),some (.datum 1 true .start),some (.starter 2 false .zo),none,some (.datum 2 false .zo),none,some (.starter 2 false (.active .p .o)),some (.starter 2 true (.active .p .z)),some (.head .zo),some (.starter 2 false .copy),some (.starter 2 true .copy),some (.datum 2 false (.active .p .o)),some (.datum 2 true (.active .p .z)),some (.left (.active .p .o)),some (.left (.active .p .z)),some (.datum 2 false .copy),some (.datum 2 true .copy),some (.starter 2 false (.active .q .e)),some (.starter 2 true (.active .q .e)),some (.head (.active .p .o)),some (.starter 2 false (.active .p .z)),some (.starter 2 true (.active .p .o)),some (.left (.active .p .oz)),some (.left .copy),some (.left (.active .p .zz)),some (.left (.active .p .zo)),some (.head .copy),some (.datum 2 false (.active .q .e)),some (.datum 2 true (.active .q .e)),some (.left (.active .q .e)),some (.datum 2 false (.active .p .z)),some (.datum 2 true (.active .p .o)),some (.left (.active .p .e)),some (.starter 2 false (.active .q .zo)),some (.starter 2 true (.active .q .zz)),some (.head (.active .q .e)),some (.left (.active .q .z)),some (.left (.active .q .o)),some (.head (.active .p .z)),some (.datum 2 false (.active .q .zo)),some (.datum 2 true (.active .q .zz)),some (.left (.active .q .zo)),some (.left (.active .q .zz)),some (.left (.active .q .oz)),some (.head (.active .q .zo)),some (.left (.active .s .e)),some (.left (.active .s .z)),some (.left (.active .s .o)),some (.left (.active .s .zz)),some (.left (.active .s .zo)),some (.left (.active .s .oz))]

private theorem slice0 :
    (List.range' 0 8).all (rowOK model decode)=true := by decide

private theorem slice1 :
    (List.range' 8 8).all (rowOK model decode)=true := by decide

private theorem slice2 :
    (List.range' 16 8).all (rowOK model decode)=true := by decide

private theorem slice3 :
    (List.range' 24 8).all (rowOK model decode)=true := by decide

private theorem slice4 :
    (List.range' 32 8).all (rowOK model decode)=true := by decide

private theorem slice5 :
    (List.range' 40 8).all (rowOK model decode)=true := by decide

private theorem slice6 :
    (List.range' 48 7).all (rowOK model decode)=true := by decide

private theorem indices : List.range decode.size = List.range' 0 8 ++ List.range' 8 8 ++ List.range' 16 8 ++ List.range' 24 8 ++ List.range' 32 8 ++ List.range' 40 8 ++ List.range' 48 7 := by decide

private theorem allChecked : (List.range decode.size).all (rowOK model decode)=true := by
  rw [indices]
  simp only [List.all_append,slice6,slice5,slice4,slice3,slice2,slice1,slice0,Bool.and_true]

theorem numericRows : AllRows model decode :=
  fun i I => List.all_eq_true.mp allChecked i (List.mem_range.mpr I)

theorem rootDecode : decode.getD 0 none=some .far := rfl
theorem rootEntry : (0,[0,0])∈model.entries := by decide

/-- A symbolic successful packed episode is covered by the exact
finite-product check; no support from the generator is assumed. -/
theorem symbolicAllowedAvoidsForbidden {ins outs more : List Nat} {s : Outer}
    (path : Path .far ins outs s) (endWord : finish s=some more)
    (accepted : allowed.accept (allowed.read 0 ins)=true) :
    forbiddenPadded.accept (forbiddenPadded.read 0 ([0,0]++outs++more))=false := by
  obtain ⟨j,J,P⟩ := numericPath numericRows rootDecode path
  exact noSuccessfulAllowedToFatal rootEntry P (numericFinish numericRows J endWord) accepted

#print axioms numericRows
#print axioms symbolicAllowedAvoidsForbidden
end BB6.F368.BufferedTable
