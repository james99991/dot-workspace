"""Produce a finite blank-root link across the first 2298 exception only."""
import json
from pathlib import Path
import sys
proposal = Path(sys.argv[1])
rows = list(map(json.loads, (proposal / "donors.jsonl").read_text().splitlines()))
a, b = rows[:2]
assert int(a["i"]) < int(b["i"])
assert [int(r["s"]["r"][2][1]).bit_length()-1 for r in (a,b)] == [1644, 1600]
stage = [row for row in json.loads((proposal / "plan.json").read_text())["include"] if row["stage"] == 0]
assert [r["id"] for r in stage] == [f"E0P{i}" for i in range(15)]
limit = len(stage) if len(sys.argv)==2 else int(sys.argv[2])
assert 1<=limit<=len(stage)
out_name = "blankH452Through1600" if limit==len(stage) else f"blankH452ThroughE0Part{limit-1}"
end_name = "h452EarlyEnd1600" if limit==len(stage) else f"h452EarlyEndE0Part{limit-1}"
stage = stage[:limit]
end = list(map(json.loads,(proposal / f"{stage[-1]['id']}.jsonl").read_text().splitlines()))[-1]
if limit==15: assert end==b
else: assert int(a['i']) < int(end['i']) < int(b['i'])
def config(s):
    mode = {0:"mAR",1:"mBR",2:"mCL",4:"mEL",5:"mFL"}[s["q"]]
    def side(x):
        assert all(t in {"O","Z","W"} and int(w)>0 for t,w in x)
        return "[" + ",".join(f"(.{t},{int(w)-1})" for t,w in x) + "]"
    return f"⟨.{mode},{side(s['l'])},{side(s['r'])}⟩"
print("import H452Through1644Linked")
for item in stage:
    print("import H452Late2298"+item["id"])
print("""namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance
private theorem e0Cast {n m : Nat} {s t : Config} (H : MacroAt n s)
    (ht : n=m) (hc : s=t) : MacroAt m t := ht ▸ hc ▸ H
""")
print(f"def {end_name} : Config := "+config(end["s"]))
print(f"theorem {out_name} : MacroAt {int(end['i'])} {end_name} := by")
prev="blankH452Through1644"
for i,item in enumerate(stage):
    tape="(by decide +kernel)" if i==0 else "(by first | rfl | decide +kernel)"
    print(f"  have P{i} := h452Late2298{item['id']} (e0Cast {prev} (by first | rfl | decide +kernel) {tape})")
    prev=f"P{i}"
print(f"  exact e0Cast {prev} (by first | rfl | decide +kernel) (by first | rfl | decide +kernel)")
print(f"#print axioms {out_name}\nend BB6.H452")
