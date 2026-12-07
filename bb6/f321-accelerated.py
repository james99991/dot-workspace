#!/usr/bin/env python3
"""Independent exact block simulation of the F321 counter map, not a proof of nonhalting."""
import sys
a = d = 1
ct = dict(H=0, F=0, M=0, E=0)
r = total = k = 0
target = int(sys.argv[1]) if len(sys.argv)>1 else 1000
while r < target:
    S = a+d
    if a==d+1:
        print(f"TERMINAL: macros={total}, resets={r}, blocks={k}, aHex={a:x}, dHex={d:x}",flush=True)
        break
    if a>=d+2 or d>=3*a+1:
        high=a>=d+2
        if high:
            base=2*(d+3)
            offset=4
            slope=1
            scale=1
        else:
            base=4*(a+2)
            offset=7
            slope=6
            scale=2
        h=max(0,(S.bit_length()-base.bit_length())//scale)
        while h>0 and (base<<(scale*(h-1)))>S+slope*(h-1)+offset:
            h-=1
        while (base<<(scale*h))<=S+slope*h+offset:
            h+=1
        assert h>=1 and (base<<(scale*(h-1)))<=S+slope*(h-1)+offset
        T=S+slope*h
        if high:
            d=((d+3)<<h)-3
            a=T-d
            ct['H']+=1
        else:
            a=((a+2)<<(2*h))-2
            d=T-a
            ct['F']+=1
        total+=h
    else:
        if a==d:
            a,d=2*a+4,1
            ct['E']+=1
        else:
            a,d=4*a+6,2 if (d-a)%2==0 else 1
            ct['M']+=1
        total+=1
        r+=1
        if r%100000==0:
            print(dict(resets=r,blocks=k+1,counter_moves=total,bits=a.bit_length(),phase=d,mod64=hex(a & ((1<<64)-1))),flush=True)
    k+=1
else:
    if target == 1000:
        assert (r, total, d)==(1000, 288905, 1)
        assert f"{a & ((1<<256)-1):064x}"=="bfccb133ddc4493c4b20b89bc5600a219a5621046c40eeef3b75c6663c53d35e"
    print(dict(status="finite prefix only",resets=r,blocks=k,counter_moves=total,bits=a.bit_length(),counts=ct,mod256=hex(a & ((1<<256)-1))),flush=True)
