"""Generate a Lean arithmetic certificate on two symbolic snapshots."""
import json,sys
from pathlib import Path
assert len(sys.argv)==4
fixture=json.loads(Path(sys.argv[1]).read_text())
q,n=map(int,sys.argv[2:])
assert min(q,n)>=0
def frame(f):
    m=f["mode"]
    assert m in {"mAR","mBR","mCL","mEL","mFL"}
    def st(a):
        s=[]
        for r in a:
            assert r["tag"] in {"O","Z","W"}
            b=int(r["base"])
            t=[int(x) for x in r["tags"]]
            assert min([b,*t])>=0
            s.append(f"(.{r['tag']}, {b}, [{','.join(map(str,t))}])")
        return ",\n".join(s)
    return "⟨."+m+", [\n"+st(f["left"])+"\n], [\n"+st(f["right"])+"\n]⟩"
print("import H452SymbolicSuffixDebit")
print("namespace BB6.H452.Symbolic\nset_option exponentiation.threshold 4096\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536")
print("def actualRepairFullCandidateIn : SymConfig := "+frame(fixture["start"]))
print("def actualRepairFullCandidateOut : SymConfig := "+frame(fixture["stop"]))
print(f"""
private theorem suffixOK :
    checkDebit {q} {n} 1 (storedBanks actualRepairFullCandidateIn.L).reverse.tail
      (storedBanks actualRepairFullCandidateOut.L).reverse.tail=true := by
  decide +kernel

/-- Arithmetic fact on the declared prepared endpoints, independently
of how the endpoint is reached. All copied variables cancel. -/
theorem h452FifthPreparedDebit (e : Nat → Nat) :
    DTwoSuffixSpent {q} {n} (physicalBanks e actualRepairFullCandidateIn.L)
      (physicalBanks e actualRepairFullCandidateOut.L) :=
  symbolicSuffixDebitOfCheck e _ _ _ _ suffixOK

#print axioms h452FifthPreparedDebit
end BB6.H452.Symbolic""")
