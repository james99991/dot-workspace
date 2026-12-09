"""Finite exact blank-root link across checked pieces of the second repair."""
import json,sys
from pathlib import Path
p=Path(sys.argv[1])
count=int(sys.argv[2])
assert 1<=count<=29
slots=[x for x in json.loads((p/'plan.json').read_text())['include'] if x['stage']==1]
assert [s['id'] for s in slots]==[f'E1P{i}' for i in range(29)]
end=json.loads((p/f'E1P{count-1}.jsonl').read_text().splitlines()[-1])
q=end['s']['q']
mode={0:'mAR',1:'mBR',2:'mCL',4:'mEL',5:'mFL'}[q]
def tape(xs):
    return '['+','.join(f'(.{k},{int(v)-1})' for k,v in xs)+']'
print('import H452Through2162Early')
for i in range(count):
    print(f'import H452Late2298E1P{i}')
print("""namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance
private theorem exactE1Cast {n m : Nat} {s t : Config} (H : MacroAt n s)
    (ht : n=m) (hc : s=t) : MacroAt m t := ht ▸ hc ▸ H
""")
name=f'blankH452ThroughE1Part{count-1}'
print(f'def exactE1End{count} : Config := ⟨.{mode},{tape(end["s"]["l"])},{tape(end["s"]["r"])}⟩')
print(f'theorem {name} : MacroAt {end["i"]} exactE1End{count} := by')
prev='blankH452Through2162'
for i in range(count):
    print(f'  have P{i} := h452Late2298E1P{i} (exactE1Cast {prev} (by first | rfl | decide +kernel) (by first | rfl | decide +kernel))')
    prev=f'P{i}'
print(f'  exact exactE1Cast {prev} (by first | rfl | decide +kernel) (by first | rfl | decide +kernel)')
print(f'#print axioms {name}\nend BB6.H452')
