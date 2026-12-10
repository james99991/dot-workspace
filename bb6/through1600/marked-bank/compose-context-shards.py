"""Compose separately kernel-checked contextual shards at exact boundaries."""
import json,re,sys
from pathlib import Path
out=Path(sys.argv[1]); whole=sys.argv[2]; parts=sys.argv[3:]
assert parts and all(re.fullmatch(r'Context[A-Za-z]*\d+',x) for x in [whole]+parts)
rec=[json.loads((out/(x+'.json')).read_text()) for x in parts]
print('\n'.join('import H452'+p for p in parts))
print('namespace BB6.H452.Symbolic\nset_option maxRecDepth 8192\nset_option maxHeartbeats 0')
print(f'def {whole}Start := {parts[0]}Start\ndef {whole}Done := {parts[-1]}Done')
for i,(a,b) in enumerate(zip(parts,parts[1:])):
    # Audit proposals too; the theorem still rechecks the generated literal boundary.
    assert rec[i]['stop']==rec[i+1]['start']
    print(f'private theorem glue{i} : {a}Done={b}Start := rfl')
total=sum(int(r['elapsed']) for r in rec)
print(f'''theorem {whole}Sound (u : SL) (env : Nat → Nat) (n : Nat)
    (At : MacroAt n (interp env (addLeftContext u {whole}Start))) :
    MacroAt (n+{total}) (interp env (addLeftContext u {whole}Done)) := by''')
print(f'  have P0 := {parts[0]}Sound u env n At')
for i,p in enumerate(parts[1:]):
    print(f'  rw [glue{i}] at P{i}')
    print(f'  have P{i+1} := {p}Sound u env _ P{i}')
    print(f'  rw [Nat.add_assoc] at P{i+1}')
print(f'  exact P{len(parts)-1}\n#print axioms {whole}Sound\nend BB6.H452.Symbolic')
