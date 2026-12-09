"""Generate the downstream root link, once the full third repair is certified."""
from pathlib import Path
import json,sys
rows=list(map(json.loads,Path(sys.argv[1]).read_text().splitlines()))
assert rows[0].get('moves',0)==0 and rows[-1]['moves']==63
count=len(rows)-1
print("import H452ThroughE2Part32")
for i in range(count):
    print(f"import H452Late2298O2P{i}")
print("""namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance
private theorem finalArcCast {n m : Nat} {s t : Config} (H : MacroAt n s)
    (ht : n=m) (hc : s=t) : MacroAt m t := ht ▸ hc ▸ H
""")
end=f'h452Late2298O2P{count-1}Target'
print(f'theorem blankH452Through2298FromE2 : MacroAt {end}.time {end}.config := by')
prev='blankH452ThroughE2Part32'
for i in range(count):
    print(f'  have P{i} := h452Late2298O2P{i} (finalArcCast {prev} (by first | rfl | decide +kernel) (by first | rfl | decide +kernel))')
    prev=f'P{i}'
print(f'  exact {prev}\n#print axioms blankH452Through2298FromE2\nend BB6.H452')
