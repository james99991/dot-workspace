#!/usr/bin/env python3
"""Exact finite cylinder predecessors; an open frontier is inconclusive.

A cylinder is (state, relative offset of leftmost constraint, constraints),
with '?' for a cell left unconstrained. All unspecified cells may be anything.
"""
import argparse,json
from collections import defaultdict

def parse(s):
    rows=s.split("_")
    assert rows and all(len(r)==6 for r in rows)
    inv=defaultdict(list)
    stops=[]
    for f,row in enumerate(rows):
        for a in range(2):
            c=row[3*a:3*a+3]
            if c=="---":
                stops.append((f,0,str(a)))
            else:
                w,d,q=c
                assert w in "01" and d in "LR" and 0<=ord(q)-65<len(rows)
                inv[ord(q)-65].append((f,str(a),w,1 if d=="R" else -1))
    return inv,stops

def prev(p, inv):
    state,off,s=p
    for f,a,w,d in inv[state]:
        at=-d-off # overwritten cell relative to the successor head
        if 0<=at<len(s):
            if s[at] not in ('?',w): continue
            yield f,off+d,s[:at]+a+s[at+1:]
        elif at<0:
            yield f,0,a+"?"*(-at-1)+s
        else:
            yield f,off+d,s+"?"*(at-len(s))+a

def search(code, depth, cap):
    inv,seeds=parse(code)
    seen=set(seeds)
    wave=list(seeds)
    levels=[]
    for d in range(depth+1):
        levels.append(len(wave))
        if any(f==0 and "1" not in s for f,_,s in wave):
            return {"outcome":"blank-halt-candidate","depth":d,"cylinders":len(seen),"levels":levels}
        if not wave:
            return {"outcome":"finite-closure-candidate","depth":d,"cylinders":len(seen),"levels":levels}
        if d==depth:break
        out=[]
        for p in wave:
            for q in prev(p,inv):
                if q in seen:continue
                seen.add(q)
                out.append(q)
                if len(seen)>=cap:
                    return {"outcome":"open-size-limit","depth":d+1,"cylinders":len(seen),"levels":levels}
        wave=out
    return {"outcome":"open-depth-limit","depth":depth,"cylinders":len(seen),"levels":levels}

if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("machine");a.add_argument("--depth",type=int,default=128)
    a.add_argument("--cap",type=int,default=200000)
    x=a.parse_args()
    assert search("1RB---_------",10,100)["depth"]==1
    assert search("0RA0RA",10,100)["outcome"]=="finite-closure-candidate"
    print(json.dumps(search(x.machine,x.depth,x.cap)))
