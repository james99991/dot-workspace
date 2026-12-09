"""Join all finite paths to the previously checked blank-tape proof."""
import json
from pathlib import Path
import sys
rows=[json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
planfile=Path(sys.argv[2])
plan=json.loads(planfile.read_text())["include"]
arcs=[[json.loads(line) for line in (planfile.parent/f"ordinary{i}.jsonl").read_text().splitlines()] for i in range(3)]
assert len(rows)==7 and [int(r["s"]["r"][2][1]).bit_length()-1 for r in rows]==[1644,1600,2162,2166,2168,2172,2298]
def arithmetic(row):
    w=[int(v) for tag,v in row["s"]["l"] if tag=="W"]
    assert w[-1]==2 and 4**(len(w)+1)==int(row["s"]["r"][2][1])
    return f"⟨{int(row['i'])},{w[0]},["+",".join(map(str,w[1:-1]))+"]⟩"
print("import H452Through1644Linked\nimport OrdinaryWeakRun")
for stage,arc in enumerate(arcs):
    for part in range(len(arc)-1):
        print(f"import H452Late2298O{stage}P{part}")
for slot in plan:
    key=slot["id"]
    assert key==f"E{slot['stage']}P{slot['part']}"
    print(f"import H452Late2298{key}")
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
for i in range(1,len(rows)):
    print(f"def dTwo2298Data{i} : DTwoArithmetic := "+arithmetic(rows[i]))

for stage,(entry,exit,next_,count) in enumerate([(1644,1600,2162,281),(2162,2166,2168,1),(2168,2172,2298,63)]):
    idx=2*stage+1
    print(f"theorem blankH452Through{exit} : MacroAt dTwo2298Data{idx}.time dTwo2298Data{idx}.config := by")
    prev=f"blankH452Through{entry}"
    indices=[s for s in plan if s["stage"]==stage]
    assert indices and [s["part"] for s in indices]==list(range(len(indices)))
    for slot in indices:
        key=slot["id"]
        print(f"  have P{key} := h452Late2298{key} (lateCast {prev} (by decide +kernel) (by decide +kernel))")
        prev=f"P{key}"
    print(f"  exact lateCast {prev} (by decide +kernel) (by decide +kernel)")
    print(f"#print axioms blankH452Through{exit}")
    print(f"theorem blankH452Through{next_} : MacroAt dTwo2298Data{idx+1}.time dTwo2298Data{idx+1}.config := by")
    assert arcs[stage][-1]["moves"]==count
    prev=f"blankH452Through{exit}"
    for part in range(len(arcs[stage])-1):
        print(f"  have P{part} := h452Late2298O{stage}P{part} (lateCast {prev} (by decide +kernel) (by decide +kernel))")
        prev=f"P{part}"
    print(f"  exact lateCast {prev} (by decide +kernel) (by decide +kernel)")
    print(f"#print axioms blankH452Through{next_}")
print("end BB6.H452")
