"""Convert an untrusted JSON proposal into a Lean kernel-checkable replay."""
import json,re,sys
from pathlib import Path
src=json.loads(Path(sys.argv[1]).read_text())
name=sys.argv[2]
assert re.fullmatch(r'[A-Z][A-Za-z0-9_]*',name)
def stack(l):
    return '[\n'+',\n'.join(f"(.{x['tag']},{int(x['base'])},["+','.join(str(int(t)) for t in x['tags'])+"])" for x in l)+'\n]'
def compact_right(r, start):
    h=(len(r)-2)//2
    assert h>=9 and len(r)==2*h+2
    for i in range(7,h):
        o,w=r[2+2*i:4+2*i]
        assert o==dict(tag='O',base='1',tags=[])
        assert w==dict(tag='W',base=str(1+(2*4**i if start != (i==h-1) else 0)),tags=[i])
    x="1+2*4^i" if start else "1"
    end="1" if start else f"1+2*4^{h-1}"
    return f"({stack(r[:16])} ++ packRails (((List.range' 7 {h-8}).map (fun i => ({x},[i]))) ++ [({end},[{h-1}])]))"
def whole(t,start):
    r=compact_right(t['right'],start) if "--compact" in sys.argv else stack(t['right'])
    return f"⟨.{t['mode']},"+stack(t['left'])+','+r+'⟩' 
print(f'''import H452SymbolicCore
namespace BB6.H452.Symbolic
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def {name}Start : SymConfig := {whole(src['start'],True)}
def {name}Done : SymConfig := {whole(src['stop'],False)}
def {name}Schedule : List Bool := "{src["schedule"]}".toList.map (· == '1')
theorem {name}Calc : replay {name}Schedule {name}Start = some ({int(src["elapsed"])}, {name}Done) := by
  decide +kernel
theorem {name}Sound (env : Nat → Nat) (n : Nat)
    (At : MacroAt n (interp env {name}Start)) :
    MacroAt (n+{int(src["elapsed"])}) (interp env {name}Done) :=
  replay_sound env {name}Schedule {name}Calc At
#print axioms {name}Sound
end BB6.H452.Symbolic''')
