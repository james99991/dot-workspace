#!/usr/bin/env python3
"""Emit the 25 original macro moves between the second and third tall calls.
Measured widths become arbitrary symbolic widths with the same parity/positivity.
The Lean kernel checks each move; the prepared trace is only a generator input.
"""
import json,sys,re
rows=[json.loads(l) for l in open(sys.argv[1])][9:35]
m={0:'.mAR',1:'.mBR',2:'.mCL',4:'.mEL',5:'.mFL'}
def S(v,side):
    ws=v.split()
    out=[]
    for tag,num in [(e[0], e[1:]) for e in ws]:
        w=int(num)
        is_tail=False
        if tag=='W':
            if w>=9370833000:
                value=f'2*b+{6+w-9370833095}'; is_tail=side=='R'
            elif w>=418867000:
                value=f'2*a+{5+w-418867560}'
            elif w>=7149000:
                value=f'z+{4+w-7149307}'; is_tail=side=='L'
            else: value=str(w-1)
        else: value=str(w-1)
        out.append(f'(.{tag},{value})')
        if is_tail: break
    else: raise ValueError(ws)
    return '::'.join(out+[side])
def frame(row):
    return '⟨'+m[row['q']]+','+S(row['l'],'L')+','+S(row['r'],'R')+'⟩'
print('''import CanonicalRenewal
namespace BB6.H452
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
/-- The measured middle relay between the second and third tall calls.
Both deep tapes are opaque; the right head is temporarily displaced by
a newly deposited width, then restored exactly at its old index. -/
theorem h452TripleMiddleRelay {n : Nat} (a b z : Nat)
    (L : List (TokL × Nat)) (R : List (TokR × Nat))
    (H0 : MacroAt n''')
print('      '+frame(rows[0])+') :')
print('    MacroAt (n+25) '+frame(rows[-1])+' := by')
for i,row in enumerate(rows[1:],1):
    print(f'  have H{i} : MacroAt (n+{i}) {frame(row)} :=')
    print(f'    .next H{i-1} (by core_step)')
print('  exact H25')
print('#print axioms h452TripleMiddleRelay\nend BB6.H452')
