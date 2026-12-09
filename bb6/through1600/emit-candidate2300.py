"""Generate a Lean guard check for the counted fourth-repair output, not its ancestry."""
import sys,json
from pathlib import Path
row=json.loads(Path(sys.argv[1]).read_text().splitlines()[-1])
s=row['s']
N=int(s['r'][2][1])
assert N==2**2300
h,*T,end=(int(w) for k,w in s['l'] if k=='W')
assert end==2
assert N==1024*4**(len(T)-2)
print("""import H452WeakOrdinaryPrepay
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096
""")
print(f'def h452Candidate2300 : DTwoArithmetic := ⟨{row["i"]},{h},{T}⟩')
print("""
private theorem candidate2300Pays146 :
    h452WeakOrdinaryPrepayCheck 146 h452Candidate2300.tailWidths=true := by decide +kernel
private theorem candidate2300Fails147 :
    h452WeakOrdinaryPrepayCheck 147 h452Candidate2300.tailWidths=false := by decide +kernel

/-- This counted-model candidate funds 146 weak ordinary returns
and fails the 147th guard. It is not a blank-tape ancestry theorem. -/
theorem h452Candidate2300ExactOrdinaryHorizon :
    (∃ r, dTwoCheckedOrdinaryRunWeak 146 h452Candidate2300=some r) ∧
      dTwoCheckedOrdinaryRunWeak 147 h452Candidate2300=none := by
  constructor
  · exact h452WeakOrdinaryPrepaidSpan 146 h452Candidate2300
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ((h452WeakOrdinaryPrepayCheckIff _ _).mp candidate2300Pays146)
  · cases C : dTwoCheckedOrdinaryRunWeak 147 h452Candidate2300 with
    | none => rfl
    | some r =>
      have B := (h452WeakOrdinaryPrepaidIff 146 h452Candidate2300 (by decide)).mp ⟨r,C⟩
      have P := (h452WeakOrdinaryPrepayCheckIff _ _).mpr B.2.2.2.2
      rw [candidate2300Fails147] at P
      contradiction

#print axioms h452Candidate2300ExactOrdinaryHorizon
end BB6.H452""")
