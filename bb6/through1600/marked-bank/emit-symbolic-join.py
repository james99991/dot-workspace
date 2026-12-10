"""Compose only the checked prefix of repair shards, using their exact Lean boundaries."""
import json,re,sys
from pathlib import Path
src, count_arg = Path(sys.argv[1]),sys.argv[2]
allparts=json.loads(src.read_text())
count=int(count_arg)
assert 1<=count<=len(allparts)
parts=allparts[:count]
assert parts[0]["from"]==4841
for p,q in zip(parts,parts[1:]):
    assert p["to"]==q["from"]
    assert re.fullmatch(r"[A-Za-z0-9_]+",p["part"])
print("import H452SymbolicJoined4841")
for p in parts:
    assert re.fullmatch(r"[A-Za-z0-9_]+",p["pathName"])
    print("import "+p["pathName"])
print("namespace BB6.H452.Symbolic\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536")
print("private theorem entryJoin : actualRepairActiveOut=actual"+parts[0]["part"]+"In := rfl")
for i,(p,q) in enumerate(zip(parts,parts[1:])):
    print("private theorem join"+str(i)+" : actual"+p["part"]+"Out=actual"+q["part"]+"In := rfl")
from_pts = Path(sys.argv[3]).read_text()
k=int(re.search(r'MacroAt \(n\+(\d+)\)',from_pts).group(1))
total=k+sum(int(p["macro"]) for p in parts)
name="h452SymbolicRepairThrough"+str(parts[-1]["to"])
print("theorem "+name+" (env : Nat → Nat) (n : Nat)")
print("    (At : MacroAt n (interp env actualRepairToActiveIn)) :")
print("    MacroAt (n+"+str(total)+") (interp env actual"+parts[-1]["part"]+"Out) := by")
print("  have H0 := h452RepairThrough4841Symbolic env n At")
print("  rw [entryJoin] at H0")
for i,p in enumerate(parts):
    print(f"  have H{i+1} := actual{p['part']}Sound env _ H{i}")
    print(f"  rw [Nat.add_assoc] at H{i+1}")
    if i+1<count:
        print(f"  rw [join{i}] at H{i+1}")
print(f"  exact H{count}")
print("#print axioms "+name+"\nend BB6.H452.Symbolic")
