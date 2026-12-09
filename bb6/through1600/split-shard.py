"""Split one slow E0 shard without changing its mathematical endpoints."""
import json,re,subprocess,sys
from pathlib import Path
emitter, proposal, out = map(Path,sys.argv[1:4])
shard = sys.argv[4]
parts=int(sys.argv[5])
assert shard in {"E0P6","E0P11","E1P2","E1P3","E1P4","E1P6","E1P9","E1P14","E1P16","E1P21","E1P24","E1P25","E2P1","E2P8","E2P9","E2P11","E2P16","E2P18","E2P21","E2P26","E2P28","E2P29","E2P32"} and 2 <= parts <= 8
out.mkdir(parents=True,exist_ok=True)
thm="h452Late2298"+shard
root="H452Late2298"+shard
entries=[]
for i in range(parts):
    name=root+f"Part{i}"
    lemma=thm+f"Part{i}"
    src=subprocess.check_output(["node",str(emitter),str(proposal/f"{shard}.jsonl"),
                                 "0","1",lemma,"512",str(i),str(parts)],text=True)
    pattern=rf"^theorem {lemma} \(h : MacroAt (\d+) ({lemma}S0)\) : MacroAt (\d+) ({lemma}S\d+) := by$"
    m=re.search(pattern,src,re.M)
    assert m, name
    start,srcCfg,end,dstCfg=m.groups()
    if entries: assert start==entries[-1][3],name
    entries.append((name,lemma,start,end,srcCfg,dstCfg))
    header="import H452LateBase\nnamespace BB6.H452\n"
    body=src.replace("set_option maxRecDepth 8192\n","set_option maxRecDepth 65536\n")
    (out/f"{name}.lean").write_text(header+body+"end BB6.H452\n")
rows=list(map(json.loads,(proposal/f"{shard}.jsonl").read_text().splitlines()))
assert entries[0][2]==rows[0]["i"] and entries[-1][3]==rows[-1]["i"]
with (out/f"{root}.lean").open("w") as f:
    def emit(s): print(s,file=f)
    for name,*_ in entries: emit(f"import {name}")
    emit("namespace BB6.H452\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536")
    entry=entries[0]; exit=entries[-1]
    emit(f"theorem {thm} (start : MacroAt {entry[2]} {entry[4]}) : MacroAt {exit[3]} {exit[5]} := by")
    emit(f"  have P0 := {entry[1]} start")
    for i,(_,lemma,_,_,_,_) in enumerate(entries[1:],1):
        # Both endpoints are literal copies of the same ledger cut.
        emit(f"  have P{i} := {lemma} P{i-1}")
    emit(f"  exact P{parts-1}\n#print axioms {thm}\nend BB6.H452")
