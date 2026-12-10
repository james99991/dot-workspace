"""Audit exact integer reserve quotients across the previously matched repair pair.

Input 1: the five rows from H452ExportOldDonors. Input 2: the prepared
closure ledger from MATCHED-REPAIR-PAIRS.md. Not a reachability proof.
"""
import json,sys
from pathlib import Path
old=[list(map(int,l.split(','))) for l in Path(sys.argv[1]).read_text().splitlines()]
new=[json.loads(l) for l in Path(sys.argv[2]).read_text().splitlines()][:2]
assert len(old)==5 and len(new)==2

def read(w,i):
    return divmod(w[i]-2,4**(len(w)-1-i))

want=[(507,507),(504,504),(601,601),(103,595)]
for j,row in enumerate(new):
    for k,key in enumerate(('before','after')):
        A=old[2*j+k][1:]
        B=list(map(int,row[key]))
        assert len(B)-len(A)==757
        assert A[-1]==B[-1]==2
        n=len(A)-1
        eq=[read(A,i)[0]==read(B,i)[0] for i in range(n)]
        first=next((i for i in range(n) if not eq[i]),n)
        assert (first,sum(eq))==want[2*j+k]
        active=(14,11,602,597)[2*j+k]
        gaps=[i for i in range(active) if not eq[i]]
        if (j,k)==(1,1):
            assert not eq[103] and not eq[596] and all(eq[i] for i in range(596) if i!=103)
        if k==0:
            limit=11 if j==0 else 600
            assert read(A,limit)[0]==read(B,limit)[0]==11
        print(json.dumps({"index":row["index"],"boundary":key,"matchedFromHead":first,
              "matchingTotalOf": [sum(eq),n],
              "mismatchesInActiveBand": gaps,
              "firstMismatch": [first,read(A,first)[0],read(B,first)[0]] if first<n else None}))
