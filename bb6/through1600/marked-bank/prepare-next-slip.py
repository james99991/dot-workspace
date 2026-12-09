"""Generate prepared lower-width variants for the proposed scale-2592 tape."""
import sys,runpy,contextlib,io,json
from pathlib import Path
src=Path(sys.argv[1])
ordinary2=Path(sys.argv[2])
next_donors=Path(sys.argv[3])
sys.argv=[str(src/'check-marked-start.py'),str(ordinary2)]
with contextlib.redirect_stdout(io.StringIO()):
    d=runpy.run_path(sys.argv[0])
j=d['j']
assert j==784
p=lambda x:4**x
P=[2*z-1 for z in reversed(d['R'])]
Q=[2*z-1 for z in reversed([d['y']]+d['L'])]
rows=[json.loads(a) for a in next_donors.read_text().splitlines()]
xs=[int(v) for k,v in rows[1]['s']['l'] if k=='W']
low={}
for i in range(15):
    q=p(j+i); idx=j+i+2
    base=P[j+i-1]-96*q+3 if i<13 else Q[i-13]-112*q+1
    left=max(2,base-146*14*p(idx));left+=left%2
    assert left<=xs[-idx-1]
    low[idx]=left
q=4*p(j+360)
C=256*q+(132992*q-775823)//3
idx=j+364
left=3000000*p(j+360)+3-C-145*14*p(idx);left+=left%2
assert 2<=left<=xs[-idx-1]
low[idx]=left
print(json.dumps({k:str(v) for k,v in low.items()},indent=2))
