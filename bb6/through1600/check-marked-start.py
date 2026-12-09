"""Audit whether the rooted scale-2298 donor fits the existing marked theorem."""
import json,sys
s=json.loads(open(sys.argv[1]).read().splitlines()[-1])['s']
p=lambda xs:[(k,int(v)) for k,v in xs]
left,right=p(s['l']),p(s['r'])
N=right[2][1]; e=N.bit_length()-1
assert s['q']==4 and right==[('W',2),('O',2),('W',N),('O',2),('W',10)]
assert N==2**e and (e-10)%2==0
q=(e-10)//2;j=q-360
assert left[:1]==[('O',3)] and left[2]==('Z',2) and left[-2:]==[('W',2),('O',2)]
stored=[w-1 for k,w in left[3:-2:2] if k=='W']
assert len(stored)==j+362 and left[4:-2:2]==[('Z',2)]*len(stored)
v=[]
for i,w in enumerate(stored):
    rem=w-44*4**(len(stored)-1-i)-1
    assert rem>=0 and rem%2==0, (i,rem)
    v.append(rem//2)
rest=left[1][1]-1-1216*4**q+2
assert rest>=0 and rest%2==0
x=rest//2;y,z,*rest=v;U=rest[6:]
L=v[1:347];h=v[347];R=v[348:-2];g,l=v[-2:]
assert len(U)==j+354 and len(R)==j+12 and len(L)==346
checks={
 'Y':1<=y,'G':67109090<=44*4+2*g+2,'Floor':70<=44+2*l+2,
 'Mark':3*(44*4**(j+14)+2*h+2)+76250530==136*4**(j+14),
 'YP':16*4**(j+360)<=y,
 'Deep':all(17*4**(i+3)+2<=44*4**(i+2)+2*t+2 for i,t in enumerate(R[::-1]) if i>=10),
 'Bottom':all(7*4**(i+4)//2+67108868<=44*4**(i+2)+2*t+2 for i,t in enumerate(R[::-1]) if i<11),
 'Older':all(13*4**(j+16+i)+2<=44*4**(j+15+i)+2*t+2 for i,t in enumerate(L[::-1])),
 'Head':1045*(1024*4**(j+360))//8<=3*(1216*4**(j+360)+2*x-1)+775823,
}
print(json.dumps(dict(e=e,j=j,U=len(U),L=len(L),R=len(R),g=g,l=l,checks=checks)))
