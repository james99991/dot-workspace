#!/usr/bin/env python3
"""Emit kernel-checkable prepared bank inputs. Usage: python emit-mixed-digit-prepay.py BASE.json PLUS4.json"""
import json
import sys
for suffix, path in zip(('Base','PlusFour'), sys.argv[1:], strict=True):
    data=json.load(open(path))
    W=data['widths']
    ms=data['digits']
    assert len(ms)==516 and len(W)==520 and all(0<=m<=3 for m in ms)
    with open(f'H452DigitPrepay{suffix}.lean','w') as f:
        print('''import H452DigitPrefixChecker
namespace BB6.H452
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 8192''',file=f)
        v=[]
        for i in range(0,len(W),80):
            x=f'digit{suffix}Chunk{i//80}'
            v.append(x)
            print('private def '+x+' : List Nat := [\n'+',\n'.join(W[i:i+80])+'\n]',file=f)
        w='mixedPrepared'+suffix
        m='mixedSchedule'+suffix
        print(f'def {w} : List Nat := '+' ++ '.join(v),file=f)
        print(f'def {m} : List Nat := '+str(ms),file=f)
        print(f'''theorem h452MixedPrepared{suffix}516 : digitBankPaid {m} {w} := by
  apply h452DigitPrefixChecker
  · decide +kernel
  · decide +kernel
#print axioms h452MixedPrepared{suffix}516
end BB6.H452''',file=f)
