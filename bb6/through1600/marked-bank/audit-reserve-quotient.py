"""Numerical quotient audit of prepared H452 donor packets, not reachability."""
import json, sys
from pathlib import Path

p = Path(sys.argv[1])
rows = [json.loads(s)["s"] for s in p.read_text().splitlines()][1:]
assert len(rows) >= 2
def rails(row):
    return [int(w) for k,w in reversed(row["l"]) if k=="W"]
def report(row, bank=None):
    v = rails(row) if bank is None else bank
    N = int(row["r"][2][1])
    assert N&(N-1)==0 and len(v)>=11 and v[0]==2
    tail,head = v[1:-1],v[-1]
    units=[(w-2)//4**d for d,w in enumerate(tail,1)]
    Q=4**(len(tail)-2)
    head_live = head%2==1 and head>=256*Q+(132992*Q-775823)//3
    fails = [d for d,(w,c) in enumerate(zip(tail,units), 1) if w%2!=0 or c<14]
    return {"scale": N.bit_length()-1,"count":len(v),"headPays":head_live,
            "weakGuard":head_live and not fails,"failedDepths":fails,
            "minTailReserve":min(units),"minDepths":[d for d,c in enumerate(units,1) if c==min(units)]}

for row in rows:
    print(json.dumps(report(row)))

a = rails(rows[0])
b = a.copy()
R = report(rows[0], a)
assert R["failedDepths"] == [1147] and R["headPays"]
d = 1147
b[d] += 14*4**d
R1=report(rows[0], b)
assert R1["weakGuard"]
assert all(x%4**i==y%4**i and x%2==y%2 for i,(x,y) in enumerate(zip(a,b)))
print(json.dumps({"sameShape":True,"sameResiduesAtEveryDepth":True,"sameParity":True,
                  "changedDepth":d,"extraUnits":14,
                  "lowerWeakGuard":R["weakGuard"],"raisedWeakGuard":R1["weakGuard"]}))

diffs=[]
for x,y in zip(map(rails,rows),list(map(rails,rows))[1:]):
    q, remainder = divmod(x[1]-y[1], 4)
    assert q>=0 and remainder==0
    j=1
    while j<min(len(x), len(y)) and x[j]-y[j]==q*4**j:
        assert (x[j]-2)//4**j==(y[j]-2)//4**j+q
        assert (x[j]-2)%4**j==(y[j]-2)%4**j
        j+=1
    diffs.append((q,j-1))
print(json.dumps({"verifiedFiniteDonorPairs":len(diffs),"uniformQuotientDebits":diffs}))
