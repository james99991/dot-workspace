"""Generate a Lean truncation certificate from a proposed symbolic replay JSON."""
import json,re,sys
from pathlib import Path
src=json.loads(Path(sys.argv[1]).read_text())
k=int(sys.argv[2])
name=sys.argv[3]
assert k>0 and re.fullmatch(r'[A-Z][A-Za-z0-9_]*',name)
a,b=src['start'],src['stop']
num=len(a['left'])-k
assert 0<num<len(b['left'])
assert a['left'][-num:]==b['left'][-num:]
assert len(b['left'])-num>=7
def stack(l):
    return '[\n'+',\n'.join(f"(.{x['tag']},{int(x['base'])},["+','.join(str(int(t)) for t in x['tags'])+"])" for x in l)+'\n]'
def trunc(t):
    return f"⟨.{t['mode']},"+stack(t['left'][:-num])+','+stack(t['right'])+'⟩'
print(f'''import H452AllFrames
namespace BB6.H452.Symbolic
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def {name}Start : SymConfig := {trunc(a)}
def {name}Done : SymConfig := {trunc(b)}
def {name}Schedule : List Bool := "{src["schedule"]}".toList.map (· == '1')
theorem {name}Calc : contextualReplay {name}Schedule {name}Start = some ({int(src["elapsed"])}, {name}Done) := by
  decide +kernel
theorem {name}Sound (u : SL) (env : Nat → Nat) (n : Nat)
    (At : MacroAt n (interp env (addLeftContext u {name}Start))) :
    MacroAt (n+{int(src["elapsed"])}) (interp env (addLeftContext u {name}Done)) :=
  contextualReplay_sound tickKeepsContext env u {name}Schedule {name}Calc At
#print axioms {name}Sound
end BB6.H452.Symbolic
''')
