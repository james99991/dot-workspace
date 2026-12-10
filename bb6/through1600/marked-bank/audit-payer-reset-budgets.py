"""Classify the *prepared* donors saved by audit-payer-reset-envelope.cjs."""
import json,sys
def evaluate(d):
    p=list(map(int,d["L"]))
    h=p[0]
    assert p[-1]==2 and h%2==1
    tail=p[1:-1]
    assert len(tail)>=11 and all(w%2==0 and w>=2 for w in tail)
    Q=4**(len(tail)-2)
    assert 1024*Q == 2**d["scaleBits"]
    charge=256*Q+(132992*Q-775823)//3
    qs=[(w-2)//4**depth for depth,w in enumerate(tail[::-1],1)]
    headRetired=(h-charge)//4**(len(tail)+1)
    first=h>=charge and min(qs)>=14
    # h452PaidOrdinaryIff: one paid ordinary return enters the fresh
    # bound, with new retired-head reserve and old reserves minus 14.
    predicted=0 if not first else 1+min(280,min(min(qs)-14,headRetired)//14)
    return dict(scaleExponent=d["scaleBits"],leftWidths=len(p),headPaid=h>=charge,
                minimumTailReserve=min(qs),minTailDepth=1+qs.index(min(qs)),
                retiredHeadReserveIfPaid=headRetired if first else None,
                forecastOrdinaryReturns=predicted)
for fn in sys.argv[1:]:
    x=json.load(open(fn))
    if "L" not in x["other"]:
        print(json.dumps(dict(delta=x["delta"],forecast=None)))
        continue
    a,b=x["base"],x["other"]
    q=sum(i!=j for i,j in zip(a["L"],b["L"]))
    print(json.dumps(dict(delta=x["delta"],baseline=evaluate(a),perturbed=evaluate(b),
                          differingHeadIndexedWidths=q,kernelVerified=False)))
