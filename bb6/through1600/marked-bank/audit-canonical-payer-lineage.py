"""Track the sixteen independent even surpluses in the prepared canonical formula.
This audits the formula, not the as-yet-unfinished blank-root entry proof."""
import json,sys
D=json.load(open(sys.argv[1])); F=json.load(open(sys.argv[2]))["stop"]
def evaluate(env):
    def plain(cell):
        return int(cell["base"])+2*sum(env[j] for j in cell["tags"])
    L=[plain(x) for x in F["left"] if x["tag"]=="W"]
    V=[plain(x) for x in F["right"] if x["tag"]=="W"]
    a,b,c,d=(L[0]-4)//2,(L[1]-3)//2,(L[2]-2)//2,(L[3]-1)//2
    W=[(w-1)//2 for w in L[4:]]
    k=len(W)
    if not any(env):
        assert (a,b,c,d)==tuple(int(D[k]) for k in "abcd")
        assert W==list(map(int,D["W"]))
        assert V==[2*int(D["p"])+13]+list(map(int,D["R"]))
    writes=[]
    for e in W:
        writes.append(2*a+1)
        a,b,c,d=b-1,c,d-1,e
    reserve=lambda i:4**(i+1)-4
    return [w-reserve(i) for i,w in enumerate(writes[::-1])]+[w+(-1 if i+1<len(V) else 1)*reserve(k)*4**i for i,w in enumerate(V)]
Y=evaluate([0]*16)
loc=[]
for j in range(16):
    e=[0]*16;e[j]=1
    dif=[(i,h-k) for i,(h,k) in enumerate(zip(evaluate(e),Y)) if h!=k]
    assert len(dif)==1 and dif[0][1]==2
    loc.append(dif[0][0])
assert loc==list(range(782,797))+[1144]
vs=[(x-1)//4**i for i,x in enumerate(Y)]
bad=[(i,v) for i,v in enumerate(vs[7:-1],start=7) if v<252]
assert bad==[(1143,251)]
assert 1143 not in loc
print(json.dumps(dict(variableRailPositions=loc,exactLimitingRail=1143,
    floorAtCanonicalExit=251,floorAfter188=(251-188)//16,
    floorAfter220=(251-220)//16,kernelVerified=False)))
