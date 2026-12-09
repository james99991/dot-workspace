"""Finite exact blank-root link across checked pieces of the third repair, via the intervening ordinary return."""
import json,sys
from pathlib import Path
p=Path(sys.argv[1])
count=int(sys.argv[2])
assert 1<=count<=33
slots=[x for x in json.loads((p/'plan.json').read_text())['include'] if x['stage']==2]
assert [s['id'] for s in slots]==[f'E2P{i}' for i in range(33)]
end=json.loads((p/f'E2P{count-1}.jsonl').read_text().splitlines()[-1])
q=end['s']['q']
mode={0:'mAR',1:'mBR',2:'mCL',4:'mEL',5:'mFL'}[q]
def tape(xs):
    return '['+','.join(f'(.{k},{int(v)-1})' for k,v in xs)+']'
print('import H452ThroughE1Part28\nimport H452Late2298O1P0')
for i in range(count):
    print(f'import H452Late2298E2P{i}')
print("""namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance
private theorem exactE2Cast {n m : Nat} {s t : Config} (H : MacroAt n s)
    (ht : n=m) (hc : s=t) : MacroAt m t := ht ▸ hc ▸ H
""".replace('@fun _ _ _ a b','@fun _ _ _ _ _ _ a b'))
print('theorem blankH452Through2168FromE1 : MacroAt h452Late2298O1P0Target.time h452Late2298O1P0Target.config :=')
print('  h452Late2298O1P0 (exactE2Cast blankH452ThroughE1Part28 (by first | rfl | decide +kernel) (by first | rfl | decide +kernel))')
print('#print axioms blankH452Through2168FromE1')
name=f'blankH452ThroughE2Part{count-1}'
print(f'def exactE2End{count} : Config := ⟨.{mode},{tape(end["s"]["l"])},{tape(end["s"]["r"])}⟩')
print(f'theorem {name} : MacroAt {end["i"]} exactE2End{count} := by')
prev='blankH452Through2168FromE1'
for i in range(count):
    print(f'  have P{i} := h452Late2298E2P{i} (exactE2Cast {prev} (by first | rfl | decide +kernel) (by first | rfl | decide +kernel))')
    prev=f'P{i}'
print(f'  exact exactE2Cast {prev} (by first | rfl | decide +kernel) (by first | rfl | decide +kernel)')
print(f'#print axioms {name}\nend BB6.H452')
