#!/usr/bin/env python3
"""All-time closed-tape search with run-length residues, not bounded replay.

The transition relation overapproximates every primitive transition.
Reaching an abstract halt is inconclusive; an exhausted safe graph
would be a candidate inductive invariant requiring independent checking.
"""
import argparse,json,random
from functools import lru_cache
from collections import deque

def parse(s):
    out=[]
    rows=s.split("_")
    assert rows and all(len(r)==6 for r in rows)
    for row in rows:
        mr=[]
        for a in range(2):
            c=row[3*a:3*a+3]
            if c=="---":
                mr.append(None)
            else:
                w,d,q=c
                assert w in "01" and d in "LR" and 0<=ord(q)-65<len(rows)
                mr.append((int(w),1 if d=="R" else -1,ord(q)-65))
        out.append(mr)
    return out

class Domain:
    def __init__(self,k,m,n):
        assert k>=2 and m>=1 and n>=1
        self.k,self.m,self.n=k,m,n
        self.blank=(0,(),False)
    def code(self,x):
        return x if x<self.k else self.k+(x-self.k)%self.m
    @lru_cache(maxsize=30000)
    def push(self,s,b):
        a,r,u=s
        if not r:
            return (1,(1,),False) if b else self.blank
        if b==a:
            return (a,(self.code(r[0]+1),)+r[1:],u)
        rr=(1,)+r
        return (b,rr[:self.n],u or len(rr)>self.n)
    @lru_cache(maxsize=30000)
    def pop(self,s):
        a,r,u=s
        if not r:return (self.blank,)
        h,*rr=r
        rr=tuple(rr)
        if h>1:
            if h==self.k:return ((a,(h-1,)+rr,u),(a,(self.k+self.m-1,)+rr,u))
            return ((a,(h-1,)+rr,u),)
        if not u:return ((1-a,rr,False) if rr else self.blank,)
        assert len(r)==self.n
        nxt=a^(len(r)%2)
        out=[]
        if nxt==0:out.append((1-a,rr,False) if rr else self.blank)
        for v in range(1,self.k+self.m):
            out.append((1-a,rr+(v,),True))
            if nxt==1:out.append((1-a,rr+(v,),False))
        return tuple(out)
    def abstract(self,tapes,head,d):
        """Actual bits near to far, followed by infinitely many zeros."""
        if not tapes:return self.blank
        L=max((i-head)*d for i in tapes)
        if L<0:return self.blank
        x=[int(head+d*i in tapes) for i in range(L+1)]
        runs=[]
        last=-1
        for b in x:
            if last==b:runs[-1]+=1
            else:runs.append(1);last=b
        return (x[0],tuple(map(self.code,runs[:self.n])),len(runs)>self.n)
    def contains(self,ab,ones,pos,d):
        """Exact membership, including the distinction between an open
        bound whose next zero run could be infinite and a closed tail."""
        a,r,u=ab
        if not r:return not any((i-pos)*d>=0 for i in ones)
        j=0
        for e,c in enumerate(r):
            b=a^(e&1)
            if int(pos+d*j in ones)!=b:return False
            z=j
            if b==0:
                opts=[(i-pos)*d for i in ones if (i-pos)*d>=j]
                if not opts:return False
                z=min(opts)
            else:
                while pos+d*z in ones:z+=1
            if self.code(z-j)!=c:return False
            j=z
        return u or not any((i-pos)*d>=j for i in ones)

def run(tm,dom,cap,ones_cap=0,span_cap=0,end_bits=0,validate=0,hash_mod=0,joint=False):
    assert not span_cap or span_cap>=2
    assert not end_bits or 0<end_bits<span_cap
    assert not hash_mod or span_cap and hash_mod>=3 and (hash_mod%2)
    start=(0,dom.blank,dom.blank,0,0,0,(),(),0)
    inv2=pow(2,-1,hash_mod) if hash_mod else 0
    @lru_cache(maxsize=30000)
    def half_hashes(s,size,end,d):
        a,r,u=s
        visible={}
        j=0
        for e,w in enumerate(r):
            if w>=dom.k:break
            for i in range(j,min(j+w,size)):visible[i]=a^(e&1)
            j+=w
        else:
            if u and j<size:visible[j]=a^(len(r)&1)
        for i,b in enumerate(end):
            e=size-len(end)+i
            if e in visible and visible[e]!=b:return set()
            visible[e]=b
        if size:
            if visible.get(size-1)==0:return set()
            visible[size-1]=1
        H={(0,0)} if joint else {0}
        for i in range(size):
            w=pow(2,i if d==1 else -i-1,hash_mod)
            bit=visible.get(i)
            if bit==0:continue
            add={(n+1,(v+w)%hash_mod) for n,v in H} if joint else {(v+w)%hash_mod for v in H}
            if bit==1:H=add
            else:H|=add
        return H
    def hash_fits(L,R,sl,sr,el,er,v,mass):
        if not hash_mod or max(sl,sr)>=span_cap:return True
        A=half_hashes(L,sl,el,-1);B=half_hashes(R,sr,er,1)
        if not joint:return any((v-x)%hash_mod in B for x in A)
        if ones_cap and mass<ones_cap:
            return any((mass-n,(v-x)%hash_mod) in B for n,x in A)
        return any((x+y)%hash_mod==v and (not ones_cap or tc(n+m)==mass)
                   for n,x in A for m,y in B)
    def far_push(size,end,b):
        if not end_bits:return ()
        if not size:return (1,) if b else ()
        return (b,)+end if size<end_bits else end
    def far_pop(size,end):
        return end[1:] if 0<size<=end_bits else end
    def far_actual(ones,pos,d,size):
        return tuple(int(pos+i*d in ones) for i in range(max(0,size-end_bits),size))
    @lru_cache(maxsize=30000)
    def compatible_end(s,size,end):
        if not end_bits:return True
        if not size:return not end
        if size>=span_cap:return True
        a,r,u=s
        begin=size-len(end)
        j=0
        for e,w in enumerate(r):
            if w>=dom.k:break
            for i in range(max(j,begin),min(j+w,size)):
                if end[i-begin] != (a^(e&1)):return False
            j+=w
        return True
    def sc(v):return v if v<span_cap else span_cap+(v-span_cap)%dom.m
    def push_span(v,b):
        if not span_cap:return 0
        return sc(v+1) if v else b
    def pop_span(v):
        if not span_cap or not v:return (0,)
        if v==span_cap:return (span_cap-1,span_cap+dom.m-1)
        return (sc(v-1),)
    @lru_cache(maxsize=30000)
    def span_fits(s,v):
        if not span_cap:return True
        a,r,u=s
        low=sum(r)
        wide=any(c>=dom.k for c in r)
        if u:
            if v>=span_cap:return True
            last=a^((len(r)-1)&1)
            if not last:return low+1<=v
            # A finite next zero run and then a one need at least two
            # cells. An infinite next zero run leaves no hidden support.
            return low+2<=v or (low<=v and ((v-low)%dom.m==0 if wide else v==low))
        if wide:
            return (v-low)%dom.m==0 and (v>=span_cap or low<=v)
        return sc(low)==v
    def tc(v):return v if v<ones_cap else ones_cap+(v-ones_cap)%dom.m
    def totals(v,change):
        if not ones_cap:return (0,)
        if v<ones_cap:
            return () if v+change<0 else (tc(v+change),)
        if v==ones_cap and change==-1:return (ones_cap-1,ones_cap+dom.m-1)
        return (tc(v+change),)
    @lru_cache(maxsize=30000)
    def min_mass(s):
        a,r,u=s
        ones=r[1-a::2]
        return sum(ones)+(1 if u and (a^(len(r)&1)) else 0), any(c>=dom.k for c in ones),u
    def fits(L,R,t):
        if not ones_cap:return True
        x,xx,xo=min_mass(L)
        y,yy,yo=min_mass(R)
        base=x+y
        if xo or yo:return t>=ones_cap or base<=t
        if xx or yy:
            return (t-base)%dom.m==0 and (t>=ones_cap or base<=t)
        return tc(base)==t
    def successors(n):
        q,L,R,mass,sl,sr,el,er,H=n
        move=tm[q][R[0]]
        if move is None:return
        w,d,t=move
        if d==1:
            v=dom.push(L,w)
            candidates=((t,v,b,push_span(sl,w),V,far_push(sl,el,w),far_pop(sr,er)) for b in dom.pop(R) for V in pop_span(sr))
        else:
            candidates=((t,a,dom.push(dom.push(b,w),L[0]),U,push_span(push_span(V,w),L[0]),far_pop(sl,el),far_push(push_span(V,w),far_push(V,far_pop(sr,er),w),L[0])) for a in dom.pop(L) for b in dom.pop(R) for U in pop_span(sl) for V in pop_span(sr))
        for g,a,b,U,V,E,F in candidates:
            if not compatible_end(a,U,E) or not compatible_end(b,V,F):continue
            if not span_fits(a,U) or not span_fits(b,V):continue
            Vh=((H+w-R[0])*(inv2 if d==1 else 2))%hash_mod if hash_mod else 0
            for T in totals(mass,w-R[0]):
                if fits(a,b,T) and hash_fits(a,b,U,V,E,F,Vh,T):yield (g,a,b,T,U,V,E,F,Vh)
    def belongs(n,ones,h,iq):
        f,A,B,T,SL,SR,EL,ER,H=n
        extl=max((h-i for i in ones if i<h),default=0)
        extr=max((i-h+1 for i in ones if i>=h),default=0)
        return (iq==f and dom.contains(A,ones,h-1,-1) and dom.contains(B,ones,h,1)
                and (not ones_cap or tc(len(ones))==T)
                and (not span_cap or (sc(extl)==SL and sc(extr)==SR))
                and (not end_bits or far_actual(ones,h-1,-1,extl)==EL and
                    far_actual(ones,h,1,extr)==ER)
                and (not hash_mod or sum(pow(2,i-h,hash_mod) for i in ones)%hash_mod==H))
    if validate:
        rng=random.Random(452)
        done=0
        for _ in range(validate):
            ones={i for i in range(-24,25) if rng.random()<rng.choice((0.,.04,.2,.5,.9))}
            h=rng.randrange(-28,29)
            q=rng.randrange(len(tm))
            actual=tm[q][int(h in ones)]
            if actual is None:continue
            extl=max((h-i for i in ones if i<h),default=0)
            extr=max((i-h+1 for i in ones if i>=h),default=0)
            n=(q,dom.abstract(ones,h-1,-1),dom.abstract(ones,h,1),
               tc(len(ones)) if ones_cap else 0,sc(extl) if span_cap else 0,
               sc(extr) if span_cap else 0,far_actual(ones,h-1,-1,extl),far_actual(ones,h,1,extr),
               sum(pow(2,i-h,hash_mod) for i in ones)%hash_mod if hash_mod else 0)
            assert belongs(n,ones,h,q)
            w,d,t=actual
            if w:ones.add(h)
            else:ones.discard(h)
            assert any(belongs(p,ones,h+d,t) for p in successors(n)), (n,sorted(ones),h+d,t)
            done+=1
        return {"outcome":"sampled-successor-inclusion","checked":done}
    todo=deque([start])
    parent={start:None}
    while todo:
        n=todo.popleft()
        q,L,R,mass,sl,sr,el,er,H=n
        move=tm[q][R[0]]
        if move is None:
            path=[]
            p=n
            while p is not None:path.append(p);p=parent[p]
            path.reverse()
            pos=0
            written={}
            exact_conflict=None
            for z,(zz,_,rr,_,_,_,_,_,_) in enumerate(path):
                read=rr[0]
                seen=written.get(pos,0)
                if read!=seen:
                    exact_conflict={"step":z,"state":chr(65+zz),"cell":pos,
                                    "abstract_symbol":read,"forced_symbol":seen,
                                    "written_before":pos in written}
                    break
                edge=tm[zz][read]
                if edge is None:break
                w,d,_=edge
                written[pos]=w
                pos+=d
            ones=set()
            h,iq=0,0
            for j,(f,A,B,T,SL,SR,EL,ER,H) in enumerate(path):
                extl=max((h-i for i in ones if i<h),default=0)
                extr=max((i-h+1 for i in ones if i>=h),default=0)
                if not belongs(path[j],ones,h,iq):
                    return {"outcome":"spurious-halt","visited":len(parent),"abstract_halt":len(path)-1,
                            "first_mismatch":j,"exact_read_conflict":exact_conflict,"side":"state" if iq!=f else "left" if not dom.contains(A,ones,h-1,-1) else "right",
                            "prev":path[j-1],"claim":path[j],"actual":[iq,dom.abstract(ones,h-1,-1),dom.abstract(ones,h,1)],
                            "actual_ones":sorted(i-h for i in ones)}
                actual=tm[iq][int(h in ones)]
                if actual is None:return {"outcome":"concrete-halt-candidate","steps":j,"visited":len(parent)}
                w,d,iq=actual
                if w:ones.add(h)
                else:ones.discard(h)
                h+=d
            raise AssertionError("an abstract halt agreed with every concrete state")
        for p in successors(n):
            if p in parent:continue
            parent[p]=n;todo.append(p)
            if len(parent)>=cap:return {"outcome":"open-size-limit","visited":len(parent)}
    return {"outcome":"safe-closure-candidate","visited":len(parent)}

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("machine");p.add_argument("--cap",type=int,default=300000)
    p.add_argument("--matrix",default="4:2:3,4:2:6,8:2:4,8:2:8,8:4:8,16:4:8,16:4:12")
    p.add_argument("--ones-cap",type=int,default=0)
    p.add_argument("--span-cap",type=int,default=0)
    p.add_argument("--end-bits",type=int,default=0)
    p.add_argument("--validate",type=int,default=0)
    p.add_argument("--hash-mod",type=int,default=0)
    p.add_argument("--joint",action="store_true")
    x=p.parse_args()
    for setting in x.matrix.split(","):
        k,m,n=map(int,setting.split(":"))
        dom=Domain(k,m,n)
        result=run(parse(x.machine),dom,x.cap,x.ones_cap,x.span_cap,x.end_bits,x.validate,x.hash_mod,x.joint)
        print(json.dumps({"cutoff":k,"modulus":m,"runs":n,"ones_cap":x.ones_cap,"span_cap":x.span_cap,"end_bits":x.end_bits,"hash_mod":x.hash_mod,"joint":x.joint,**result}),flush=True)
        dom.push.cache_clear();dom.pop.cache_clear()
