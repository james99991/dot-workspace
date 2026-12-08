"""Generate the final, equality-checked composition of both scale-1080 boundaries."""
import json
from pathlib import Path
import sys

rows = [json.loads(s) for s in Path(sys.argv[1]).read_text().splitlines()]
assert len(rows) == 3
modes = {0: "mAR", 1: "mBR", 2: "mCL", 4: "mEL", 5: "mFL"}
def stack(xs):
    return "[" + ",".join(f"(.{tag},{int(width)-1})" for tag, width in xs) + "]"

print("import H452Thin1076Linked")
for j in range(5):
    print(f"import H452Through1080Batch{j}")
print("""namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance

private theorem lateCast {n m : Nat} {s t : Config} (H : MacroAt n s)
    (ht : n=m) (hc : s=t) : MacroAt m t := ht ▸ hc ▸ H
""")

prev = "blankH452Through1078"
for first, last, where, label in [(0,2,1,"First"), (2,5,2,"Second")]:
    row=rows[where]; s=row["s"]; end=int(row["i"])
    print(f"def dTwo1080{label} : Config := ⟨.{modes[s['q']]},{stack(s['l'])},{stack(s['r'])}⟩")
    print(f"theorem blankH452Through1080{label} : MacroAt {end} dTwo1080{label} := by")
    for j in range(first,last):
        print(f"  have P{j} := through1080Part{j} (lateCast {prev} (by decide +kernel) (by decide +kernel))")
        prev=f"P{j}"
    print(f"  exact lateCast {prev} (by decide +kernel) (by decide +kernel)")
    prev=f"blankH452Through1080{label}"
    print(f"#print axioms {prev}")
print("end BB6.H452")
