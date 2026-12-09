"""Compile each finite ordinary arc in short kernel calls with stable memory."""
import json
import os
from pathlib import Path
import subprocess
import sys
proposal,work=map(lambda p:Path(p).resolve(),sys.argv[1:3])
gen=Path(__file__).with_name("ordinary.py").resolve()
for stage,count in enumerate((281,1,63)):
    rows=proposal/f"ordinary{stage}.jsonl"
    arc=[json.loads(line) for line in rows.read_text().splitlines()]
    assert arc[-1]["moves"]==count
    for part,(p,r) in enumerate(zip(arc,arc[1:])):
        moves=r["moves"]-p.get("moves",0)
        assert 1<=moves<=24
        label=f"2298O{stage}P{part}"
        module="H452Late"+label
        name="h452Late"+label
        source=work/(module+".lean")
        with source.open("w") as out:
            subprocess.run([sys.executable,str(gen),str(rows),str(part),str(part+1),str(moves),name],stdout=out,check=True)
        result=subprocess.run(["lean","-j1","-o",module+".olean",module+".lean"],cwd=work,
            env={**os.environ,"LEAN_PATH":str(work)},stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,check=True)
        print(result.stdout,end="",flush=True)
        assert f"'BB6.H452.{name}'" in result.stdout
        assert all(x not in result.stdout for x in ("sorryAx","ofReduceBool","implemented_by"))
