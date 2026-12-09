"""Link any checked prefix of the 281-return arc to the completed E0 proof."""
from pathlib import Path
import json,sys
rows=list(map(json.loads,Path(sys.argv[1]).read_text().splitlines()))
end=len(rows)-1 if len(sys.argv)==2 else int(sys.argv[2])
assert 1<=end<len(rows) and rows[0].get('moves',0)==0 and rows[-1]['moves']==281
outname="blankH452Through2162" if end==len(rows)-1 else f"blankH452ThroughFirstOrdinaryPart{end-1}"
last=f"h452Late2298O0P{end-1}Target"
print("import H452Through1600Early\nimport OrdinaryWeakRun")
for i in range(end):
    print(f"import H452Late2298O0P{i}")
print("""namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance
private theorem ordinaryRootCast {n m : Nat} {s t : Config} (H : MacroAt n s)
    (ht : n=m) (hc : s=t) : MacroAt m t := ht ▸ hc ▸ H
""")
print(f"theorem {outname} : MacroAt {last}.time {last}.config := by")
prev="blankH452Through1600"
for i in range(end):
    print(f"  have P{i} := h452Late2298O0P{i} (ordinaryRootCast {prev} (by first | rfl | decide +kernel) (by first | rfl | decide +kernel))")
    prev=f"P{i}"
print(f"  exact {prev}\n#print axioms {outname}\nend BB6.H452")
