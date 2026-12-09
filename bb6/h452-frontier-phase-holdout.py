"""Fit rows 10–27, then compare to counted holdouts. No blank proof."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import json
import sys
S=Path(__file__).resolve().with_name("h452-renewal-front-forecast.py")
spec=spec_from_file_location("fitted",S); m=module_from_spec(spec);spec.loader.exec_module(m)
rows={x["index"]:m.unpack(x) for line in Path(sys.argv[1]).read_text().splitlines() if (x:=json.loads(line))}
fits={s:m.model(s,rows[10+s],rows[19+s])[0] for s in range(9)}
for i in range(28,max(rows)+1):
 r=rows[i]; out=fits[(i-10)%9](*r[:2])
 print(json.dumps({"row":i,"exactTapeAndClock":out==r[2:],"exp":out[0].bit_length()-1}))
 assert out==r[2:],i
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

last=max(rows)
n,w,_=rows[last][2:]
for i in range(last+1,60):
 s=(i-10)%9
 count=m.ORDINARY[s]
 cost=lambda k:7*n//(4**(k+1)*2)
 head=n//4+(1039*n//8-775823)//3
 def ticks(w,c):return max(0,(w-2)//c)
 guards=[(281,-1),(0 if w[0]<head else 1+ticks(w[0]+2-head,cost(0)),0)]
 guards += [(ticks(w[k],cost(k)),k) for k in range(1,len(w)-1)]
 t,pos=min(guards)
 if t!=count:
  n,v=ordinary_closed(n,w,t);d=len(w)-1-pos
  print(json.dumps({"fittedBreak":i,"exp":n.bit_length()-1,"count":t,"depth":d,"credit":(v[-1-d]-2)//4**d,
                    "digest":m.digest([str(n),list(map(str,v))])}))
  if len(sys.argv)>2:
   Path(sys.argv[2]).write_text(json.dumps({"index":i-1,"afterScale":str(n),"after":list(map(str,v)),
       "source":"same-phase fitted forecast from later measured rows; not ancestry"})+"\n")
  break
 n,w=ordinary_closed(n,w,t);n,w,time=fits[s](n,w)
 print(json.dumps({"forecast":i,"exp":n.bit_length()-1,"digest":m.digest([str(n),str(time),list(map(str,w))])}))
