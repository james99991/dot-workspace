#!/usr/bin/env python3
"""Generate a small Lean check per prepared bank. Inputs are explicitly
prepared counted-model data; the resulting checks prove only their budgets.
"""
import json,sys
D={a['label']:a['W'] for a in map(json.loads,open(sys.argv[1]))}
for label,W in D.items():
    suffix={'base':'Base','plus4':'PlusFour'}[label]
    with open(f'H452TriplePrepay{suffix}.lean','w') as f:
        print('''import H452TripleClosedChecker
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 8192''',file=f)
        v=[]
        for i in range(0,len(W),80):
            x=f'bank{suffix}Chunk{i//80}'
            v.append(x)
            print('private def '+x+' : List Nat := [\n'+',\n'.join(W[i:i+80])+'\n]',file=f)
        n='triplePrepared'+suffix
        print(f'def {n} : List Nat := '+' ++ '.join(v),file=f)
        print(f'''theorem h452TriplePrepared{suffix}776 : tripleBankPaid 776 {n} := by
  apply h452TriplePrepayChecker
  · decide +kernel
  · decide +kernel
#print axioms h452TriplePrepared{suffix}776
end BB6.H452''',file=f)
