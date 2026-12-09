"""Produce a Lean-checked finite ordinary span between two proposed endpoints."""
from pathlib import Path
import json
import sys
rows=[json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
a,b,count=map(int,sys.argv[2:5])
name=sys.argv[5]
p,r=rows[a],rows[b]
def arithmetic(row):
    w=[int(v) for tag,v in row["s"]["l"] if tag=="W"]
    assert w[-1]==2 and 4**(len(w)+1)==int(row["s"]["r"][2][1])
    return f"⟨{int(row['i'])},{w[0]},["+",".join(map(str,w[1:-1]))+"]⟩"
print("""import OrdinaryWeakRun
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096""")
print(f"""def {name}Source : DTwoArithmetic := {arithmetic(p)}
def {name}Target : DTwoArithmetic := {arithmetic(r)}
theorem {name} (H : MacroAt {name}Source.time {name}Source.config) :
    MacroAt {name}Target.time {name}Target.config :=
  dTwoCheckedOrdinaryRunWeak_sound {count} _ _ (by decide +kernel) H
#print axioms {name}
end BB6.H452""")
