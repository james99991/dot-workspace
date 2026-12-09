"""Compare the decimal prepared fixture with the mathematical bank formulas.

This is an arithmetic consistency audit. Its input donor is not promoted
to an actual blank-tape witness by running this script.
"""
from pathlib import Path
import contextlib, io, json, runpy, sys

tool, ordinary2, donors, lower = sys.argv[1:5]
with contextlib.redirect_stdout(io.StringIO()):
    sys.argv = [str(Path(tool) / "check-marked-start.py"), ordinary2]
    data = runpy.run_path(sys.argv[0])

j,x,y,g,l = [data[k] for k in ("j","x","y","g","l")]
pow4 = lambda i: 4**i
P = [2*v-1 for v in reversed(data["R"])]
Q = [2*v-1 for v in reversed([y]+data["L"])]
row = json.loads(Path(donors).read_text().splitlines()[1])
actual = [int(v) for tag,v in reversed(row["s"]["l"]) if tag=="W"]
floors = {int(i):int(v) for i,v in json.loads(Path(lower).read_text()).items()}
base = {}
N = 1024*pow4(j+360)
J = (39040273408*pow4(349)-11132974)//6
UE = 4*pow4(366)+3660025632*pow4(352)+2340267520*pow4(350)+44531702
K = 448*pow4(j+360)+2*x-14522+1-5-2*(N-8700)-2*((61*N-383604-J)//3)
M = 1024*N-UE-4*(224*N-1577056)-16*J-168
debit = lambda d,k=146:k*56*pow4(d-1)
base[0] = 2
protected = [2,2*l+46,2*g+178]+[P[i]+3+44*pow4(i+2) for i in range(j-1)]
for d in range(1,j+2):
    base[d] = protected[d]-17*pow4(d)-debit(d)
for i in range(347):
    d=j+17+i
    wire = Q[i+2]-64*pow4(j+15+i)+2 if i<344 else [2*y-16*pow4(j+360)+1,K-5,M-41][i-344]
    base[d] = wire-3074958752*pow4(i)+1-(192*pow4(j-1)-4)*pow4(15+i)-debit(d)
assert j+364 not in base
for k in range(145):
    d=j+365+k
    E=512*pow4(k+j+361)
    value=11728*E+30500212-42*(144-k)*E
    assert value%6==0
    base[d]=value//6
base[len(actual)-1]=1179136*pow4(j+361+145)+4824759
assert set(base).isdisjoint(floors)
assert len(base)+len(floors)==len(actual)
for d,v in base.items():
    assert actual[d]==v, (d,actual[d]-v)
for d,v in floors.items():
    assert actual[d]>=v and (actual[d]-v)%2==0,d
print(json.dumps({"exactWidthChecks":len(base),"nonnegativeEvenSurpluses":len(floors),"size":len(actual)}))
