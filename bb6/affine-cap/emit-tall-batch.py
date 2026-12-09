"""Generate exact endpoint equality certificates for bounded fourth-child batches."""
import json,sys
data=json.load(open(sys.argv[1]))
s,e=map(int,sys.argv[2:4])
assert 0<=s<e<=812 and e-s<=64
name=f"tallBatch{s}to{e}"
W=list(map(int,data['storedWidths']))
w=[v+(1 if i+1==len(W) else -1)*3336*4**i for i,v in enumerate(W)]
clock=0
a=0
T=[]
def encode():
    return f'⟨{clock},{a},{w[0]},['+','.join(map(str,w[1:]))+'],['+','.join(f'(.{k},{v})' for k,v in T)+']⟩'
for i in range(e+1):
    if i==s: start=encode()
    if i==e: end=encode();break
    b=w[0]
    assert b>=5 and b%2==1 and len(w)>=2
    tail=w[1:]
    clock+=46+3*(72*4**(len(tail)-1)-19)
    T=[('Z',0),('W',0),('Z',0),('W',a)]+T
    a=b-5
    w=[v+(1 if j+1==len(tail) else -1)*12*4**j for j,v in enumerate(tail)]
    assert all(v>=1 and v%2==1 for v in w)
print(f"""import H452TallCut
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
def {name}Source : TallCutEntry := {start}
def {name}Target : TallCutEntry := {end}
theorem {name} (d : Nat) (T : List (TokL × Nat))
    (H : MacroAt ({name}Source.frame d T).time ({name}Source.frame d T).config) :
    MacroAt ({name}Target.frame d T).time ({name}Target.frame d T).config :=
  h452TallFourthRun_sound {e-s} _ _
    (h452TallFourthRun_frame {e-s} {name}Source {name}Target d T (by decide +kernel)) H
#print axioms {name}
end BB6.H452""")
