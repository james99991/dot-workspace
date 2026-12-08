"""Audit the sample at the older reserve boundary, NOT blank-tape reachability.

Input is the proposed counted-event row with scale and width vectors before/
after, plus relativeTime. It can be recovered by applying the repeat forecast
until its first blocked interval, then running the counted model from that
prepared tape. The identities below test this one complete replay.
"""
from collections import Counter
import hashlib
import json
import sys


def audit(row):
    a = list(map(int,row["before"]))
    b = list(map(int,row["after"]))
    n = int(row["beforeScale"])
    m = int(row["afterScale"])
    h = len(a)
    cut = 1146
    credit = lambda w,j: (w-2)//4**j
    assert h==4159 and len(b)==h+4
    assert n==2**8320 and m==256*n
    assert a[-1]==b[-1]==2 and all(w>=2 for w in a+b)

    assert all(a[-1-j]-b[-1-j]==13*4**j for j in range(1,cut-1))
    assert a[-cut]-b[-cut]==13*4**(cut-1)-2
    assert credit(a[-1-cut],cut)==10 and credit(b[-1-cut],cut)==3581

    short_head = b[0]-2783241
    bands, exceptions = Counter(), []
    for j in range(cut,h-1):
        scaled_defect, remainder = divmod(short_head,4**(h+3-j))
        assert not remainder
        q, remainder = divmod(b[-1-j]-4*a[-1-j]+15250106+scaled_defect,4**j)
        if remainder:
            exceptions.append(j)
        else:
            loss=scaled_defect+15250100
            e=(a[-1-j]-2)%4**j
            assert 4**j+loss<=4*e<2*4**j+loss
            assert credit(b[-1-j],j)==4*credit(a[-1-j],j)+q+1
            bands[q]+=1
    assert bands=={12:28,180:61,3540:959,14292:275,229332:1587}
    assert set(bands)=={56*4**r-44 for r in (0,1,3,4,6)}
    assert len(exceptions)==102
    digest=hashlib.sha256(json.dumps([row["afterScale"],row["relativeTime"],row["after"]],
        separators=(",",":")).encode()).hexdigest()
    assert digest=="d2a54ed2d11d8b3addb07bb24a83b855f5dd11d4eed8e3ccffb57d4731eb559d"
    print(json.dumps({"scope":"one prepared counted-model replay","index":row["index"],
        "suffixUniformThrough":cut-2,"affineEdge":cut-1,
        "regeneratedQuarters":[credit(a[-1-cut],cut),credit(b[-1-cut],cut)],
        "basinWordsBefore":h,"basinWordsAfter":len(b),"headExponent":b[0].bit_length()-1,
        "affineBands":dict(bands),"exceptions":exceptions,"outputDigest":digest}))


if __name__=="__main__":
    with open(sys.argv[1]) as f:
        audit(json.load(f))
