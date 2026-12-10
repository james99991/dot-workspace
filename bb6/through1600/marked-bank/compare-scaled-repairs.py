"""Compare two finite prepared repairs with earlier same-shape Lean donors.

A reported affine intercept is equality between two samples, not a
parametric proof. The final widths are indexed from the head on both
sides of each transit for this comparison.
"""
import json, sys
from pathlib import Path

def read_old(f):
    return [list(map(int,l.split(','))) for l in Path(f).read_text().splitlines()]
old = read_old(sys.argv[1])
new = [json.loads(l) for l in Path(sys.argv[2]).read_text().splitlines()]
assert len(old) in (4,5) and len(new) >= 2

def exponent(n):
    assert n > 0 and n&(n-1)==0
    return n.bit_length()-1

for idx, row in enumerate(new[:2]):
    for label in ('before','after'):
        j = 2*idx+(label=='after')
        j -= (len(old)==4)
        if j<0: continue
        x, *X = old[j]
        y = int(row[label+'Scale'])
        Y = list(map(int,row[label]))
        e = exponent(y)-exponent(x)
        assert e==1514 and len(Y)-len(X)==757
        f = 2**e
        align=[]
        for i,(u,v) in enumerate(zip(X,Y)):
            b,r = divmod(f*u-v,f-1)
            if r==0 and abs(b)<2**32: align.append([i,b])
        stop = next((i for i in range(len(align)) if align[i][0]!=i),len(align))
        print(json.dumps({"index":row['index'],"which":label,
              "scaleShift":e,"extraWords":len(Y)-len(X),
              "affinePrefix":stop,"firstIntercepts":align[:min(stop,20)],
              "moreIntercepts":align[stop:stop+20],"moreMatchCount":len(align)-stop}))

def debit(A, B):
    A,B = A[::-1],B[::-1]
    assert A[0]==B[0]==2
    q,r=divmod(A[1]-B[1],4)
    assert r==0
    d=next((k-1 for k in range(1,len(B)-1) if A[k]-B[k]!=q*4**k),len(B)-2)
    return (q,d,len(A)-d-1)

def horizon(N, w):
    for k in range(282):
        ch=N//4+(1039*N//8-775823)//3
        f=[j for j,z in enumerate(w[1:-1],1) if z<56*4**(len(w)-2-j)+2 or z%2]
        head=w[0]>=ch and w[0]%2==1
        if not head or f:
            return (k, exponent(N), head, f)
        w=[2303*N//2+4824759,w[0]+2-ch]+[z-56*4**(len(w)-2-j) for j,z in enumerate(w[1:-1],1)]+[2]
        N*=4
    raise AssertionError('no weak guard failure in range')

if len(old)==5:
    for i, row in enumerate(new[:2]):
        j=2*i
        prior=debit(old[j][1:],old[j+1][1:])
        fresh=debit(list(map(int,row['before'])),list(map(int,row['after'])))
        assert prior[0]==fresh[0]==14
        assert prior[2]==fresh[2]
        print(json.dumps({"index":row['index'],"oldDebit":prior,"newDebit":fresh}))
        P = horizon(old[j+1][0],old[j+1][1:])
        F = horizon(int(row['afterScale']),list(map(int,row['after'])))
        print(json.dumps({"index":row['index'],"oldNext":P,"newNext":F}))
        assert (P[0],P[3],F[0],F[3]) == [(97,[600],97,[600]),(183,[815],281,[280])][i]
