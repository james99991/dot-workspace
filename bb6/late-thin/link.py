"""Generate the final, equality-checked composition of the eight modules."""
import json
from pathlib import Path
import sys

rows = [json.loads(s) for s in Path(sys.argv[1]).read_text().splitlines()]
end = int(rows[1]["i"])
s = rows[1]["s"]
modes = {0: "mAR", 1: "mBR", 2: "mCL", 4: "mEL", 5: "mFL"}
def stack(xs):
    return "[" + ",".join(f"(.{tag},{int(width)-1})" for tag, width in xs) + "]"

print("import " + " ".join(f"H452LateBatch{i}" for i in range(8)))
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
print(f"def dTwoAfterThin648 : Config := ⟨.{modes[s['q']]},{stack(s['l'])},{stack(s['r'])}⟩")
print(f"""/-- From the authentic blank seed up through the later thin return, with
each shared boundary checked for both exact configuration and exact macro time. -/
theorem blankH452Through648 : MacroAt {end} dTwoAfterThin648 := by
  have P4 := thin646ThroughFour (lateCast blankH452Through646 (by decide +kernel) (by decide +kernel))
  have P5 := thin646ThroughFive P4""")
prev = "P5"
for i in range(8):
    print(f"  have P{i+6} := lateThinPart{i} (lateCast {prev} (by decide +kernel) (by decide +kernel))")
    prev = f"P{i+6}"
print(f"  exact lateCast {prev} (by decide +kernel) (by decide +kernel)")
print("#print axioms blankH452Through648\nend BB6.H452")
