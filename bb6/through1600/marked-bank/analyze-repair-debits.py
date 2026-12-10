"""Exact numerical diagnostic of the prepared repair packets, not reachability."""
import argparse,json
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("donors",type=Path,help="combined donors from check-post-repair-donors")
p.add_argument("--start",type=int,default=1)
a=p.parse_args()
rows=[json.loads(line) for line in a.donors.read_text().splitlines()][a.start:]
assert len(rows)>=2
W=lambda row:[int(v) for tag,v in reversed(row["s"]["l"]) if tag=="W"]
scale=lambda row:int(row["s"]["r"][2][1]).bit_length()-1
cert=[]
for u,v in zip(rows,rows[1:]):
    x,y=W(u),W(v)
    assert x[0]==y[0]==2
    q,r=divmod(x[1]-y[1],4)
    if r or q<0:
        cap=0
    else:
        cap=next((d-1 for d in range(1,min(len(x),len(y))) if x[d]-y[d]!=q*4**d),min(len(x),len(y))-1)
    cert.append((q,cap))
    print(json.dumps({"fromScale":scale(u),"toScale":scale(v),"unitsPerDepth":q,"exactThroughDepth":cap}))
depth=min(cap for _,cap in cert)
q=sum(q for q,_ in cert)
x,y=W(rows[0]),W(rows[-1])
assert all(x[d]-y[d]==q*4**d for d in range(1,depth+1))
print(json.dumps({"composedUnits":q,"exactThroughDepth":depth}))
