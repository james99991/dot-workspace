"""Cross-check the closed weak ordinary guard against the iterative model."""
import json, random, sys
from pathlib import Path
C=lambda q:256*q+(132992*q-775823)//3 if 132992*q>=775823 else 256*q
def closed(head,T):
    if len(T)<9:return 0,[]
    q=4**(len(T)-2); charge=C(q)
    if head%2!=1 or head<charge:return 0,[]
    terms=[(281,"cap"),(1+(head-charge)//(56*4**len(T)),"retired input head")]
    for d,w in enumerate(T[::-1],1):
        terms.append((max(0,(w-2)//(56*4**(d-1))) if w%2==0 else 0,d))
    m=min(n for n,_ in terms)
    return m,[tag for n,tag in terms if n==m]
def iterative(head,T):
    for k in range(281):
        q=4**(len(T)-2); charge=C(q)
        if len(T)<9 or head%2!=1 or head<charge:return k
        work=[]
        d=1
        for w in T[::-1]:
            if w%2 or w<56*d+2:return k
            work.append(w-56*d);d*=4
        T=[head+2-charge]+work[::-1]
        head=1179136*q+4824759
    return 281
r=random.Random(28681)
for _ in range(300):
    m=r.randint(9,43);q=4**(m-2)
    T=[2+56*4**i*r.randint(240,420)+2*r.randrange(512) for i in reversed(range(m))]
    h=C(q)+56*4**m*r.randint(240,420)+2*r.randrange(512)
    predicted,_=closed(h,T)
    assert predicted==iterative(h,T)
if len(sys.argv)>1:
    row=json.loads(Path(sys.argv[1]).read_text().splitlines()[-1])
    s=row['s']
    N=int(s['r'][2][1])
    h,*T,end=(int(w) for k,w in s['l'] if k=='W')
    assert end==2
    assert N==1024*4**(len(T)-2)
    out,why=closed(h,T)
    assert out==iterative(h,T)
    print(json.dumps(dict(scale=N.bit_length()-1,tail=len(T),weak_paid=out,first_limit=why,random_checks=300)))
