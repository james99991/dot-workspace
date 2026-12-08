"""Generate the synthetic input for prepared event 58 from counted ledgers.

Pass ledgers covering rows 0 through 36. Neither the fitted continuation nor
the resulting prepared tape is a blank-run reachability proof.
"""
import importlib.util
import json
import sys
from pathlib import Path

spec=importlib.util.spec_from_file_location('forecast',Path(__file__).with_name('h452-renewal-front-forecast.py'))
yes=importlib.util.module_from_spec(spec);spec.loader.exec_module(yes)
rows={}
for p in sys.argv[1:]:
 with open(p) as stream:
  for line in stream:
   x=json.loads(line)
   value=yes.unpack(x)
   assert x['index'] not in rows or rows[x['index']]==value
   rows[x['index']]=value

# Ordinary time-to-failure, allowing the whole fitted numerical return
# rather than the stricter f=28 Lean condition used by the certificates.
def next_boundary(N,w):
 h=len(w)
 head_charge=N//4+(1039*N//8-775823)//3
 def d(k):return N//4**(k+1)
 def limit(w,D):
  c=7*D//2
  return 0 if w<c+2 else (w-2)//c
 times=[(281,-1)]
 times.append((0 if w[0]<head_charge else 1+limit(w[0]+2-head_charge,d(0)),0))
 times += [(limit(w[i],d(i)),i) for i in range(1,h-1)]
 return min(times)

def ordinary_closed(n,w,t):
 if not t:return n,w
 scale=n*4**t
 fresh=[2303*scale//8+4824759]
 D=scale//16
 for j in range(t-1):
  fresh.append((2932*D+15250106)//3-j*(7*D//2))
  D//=4
 charge=n//4+(1039*n//8-775823)//3
 old=[w[0]+2-charge-(t-1)*(7*(n//4)//2)]
 D=n//16
 for v in w[1:-1]:
  old.append(v-t*(7*D//2))
  D//=4
 return scale,fresh+old+[2]

last=max(i for i in rows if 28<=i<=36)
n,w,_=rows[last][2:]
for i in range(last+1,last+64):
 s=(i-28)%9
 expected=yes.ORDINARY[s]
 t,pos=next_boundary(n,w)
 if t!=expected:
  N,W=ordinary_closed(n,w,t)
  assert (i,N,t,len(w)-1-pos)==(58,2**8320,30,1146)
  print(json.dumps({'index':i-1,'afterScale':str(N),'after':list(map(str,W)),
                    'source':'prepared fitted-model input; synthetic predecessor row'}))
  break
 n,w=ordinary_closed(n,w,t)
 pred,_=yes.model(s,rows[s],rows[s+10])
 n,w,_=pred(n,w)
else:
 raise RuntimeError('No prepared boundary emitted')
