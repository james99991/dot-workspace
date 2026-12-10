"""Numerical cross-check of the exact fresh-donor ordinary forecast."""
import json,sys
from pathlib import Path
old=[list(map(int,l.split(','))) for l in Path(sys.argv[1]).read_text().splitlines()]
new=[json.loads(l) for l in Path(sys.argv[2]).read_text().splitlines()][:2]
assert len(old)==5 and len(new)==2

def charge(N): return N//4+(1039*N//8-775823)//3
def reserve(w): return [(v-2)//4**(len(w)-1-i) for i,v in enumerate(w[1:-1],1)]
def pay(N,w): return w[0]%2 and w[0]>=charge(N) and all(v%2==0 and v>=2 for v in w[1:-1]) and min(reserve(w))>=14
def step(N,w):
    assert pay(N,w)
    return 4*N,[2303*N//2+4824759,w[0]+2-charge(N)]+[v-56*4**(len(w)-2-j) for j,v in enumerate(w[1:-1],1)]+[2]
def compare(N,w):
    # A returned repair head need not have the fresh-donor shape.
    N1,w1=step(N,w)
    q=N1//1024
    assert w1[0]==294784*q+4824759 and len(w1)>=13
    assert (w1[0]-charge(N1))//(64*q)==3909
    forecast=1+min(280,min(reserve(w1))//14)
    n=0
    while pay(N,w):
        N,w=step(N,w)
        n+=1
    assert n==forecast
    first=[i for i,v in enumerate(reserve(w),1) if v<14]
    return (n,N.bit_length()-1,first)
for i,row in enumerate(new):
    before=compare(old[2*i+1][0],old[2*i+1][1:])
    after=compare(int(row['afterScale']),list(map(int,row['after'])))
    assert (before,after)==[((97,1288,[600]),(97,2802,[600])),((183,1644,[815]),(281,3354,[280]))][i]
    print(json.dumps({'pair':i,'old_forecast':before,'new_forecast':after}))
