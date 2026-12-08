"""Generate the final, equality-checked composition of scale 1090, returned scale 1084 and eight ordinary returns."""
import json
from pathlib import Path
import sys

rows = [json.loads(s) for s in Path(sys.argv[1]).read_text().splitlines()]
assert len(rows) == 3
modes = {0: "mAR", 1: "mBR", 2: "mCL", 4: "mEL", 5: "mFL"}
def stack(xs):
    return "[" + ",".join(f"(.{tag},{int(width)-1})" for tag, width in xs) + "]"

print("import H452Through1080Linked")
for j in range(20):
    print(f"import H452Through1100Batch{j}")
print("""namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance

private theorem lateCast {n m : Nat} {s t : Config} (H : MacroAt n s)
    (ht : n=m) (hc : s=t) : MacroAt m t := ht ▸ hc ▸ H
""")

prev = "blankH452Through1080Second"
for first, last, where, label in [(0,15,1,"Peak"), (15,20,2,"Returned")]:
    row=rows[where]; s=row["s"]; end=int(row["i"])
    print(f"def dTwo1100{label} : Config := ⟨.{modes[s['q']]},{stack(s['l'])},{stack(s['r'])}⟩")
    print(f"theorem blankH452Through1100{label} : MacroAt {end} dTwo1100{label} := by")
    for j in range(first,last):
        print(f"  have P{j} := through1100Part{j} (lateCast {prev} (by decide +kernel) (by decide +kernel))")
        prev=f"P{j}"
    print(f"  exact lateCast {prev} (by decide +kernel) (by decide +kernel)")
    prev=f"blankH452Through1100{label}"
    print(f"#print axioms {prev}")
w=[int(v) for tag,v in rows[-1]["s"]["l"] if tag=="W"]
clock=int(rows[-1]["i"])
def arithmetic(w, t):
    return f"⟨{t},{w[0]},["+",".join(map(str,w[1:-1]))+"]⟩"
print("def dTwo1100Seed : DTwoArithmetic := "+arithmetic(w,clock))
for _ in range(8):
    n=4**(len(w)+1)
    debit=n//4+(1039*n//8-775823)//3
    assert w[0]%2 and w[0]>=debit
    assert all(v>=76*4**(len(w)-2-j)+2 and v%2==0 for j,v in enumerate(w[1:-1],1))
    w=[2303*n//2+4824759,w[0]+2-debit]+[v-56*4**(len(w)-2-j) for j,v in enumerate(w[1:-1],1)]+[w[-1]]
    clock+=29988*n+84*(len(w)-1)+137250930
assert 4**(len(w)+1)==2**1100
print("def dTwo1100Terminal : DTwoArithmetic := "+arithmetic(w,clock))
print("""theorem blankH452Through1100 :
    MacroAt dTwo1100Terminal.time dTwo1100Terminal.config := by
  apply dTwoCheckedOrdinaryRun_sound 8 dTwo1100Seed dTwo1100Terminal
  · decide +kernel
  · exact lateCast blankH452Through1100Returned (by decide +kernel) (by decide +kernel)
#print axioms blankH452Through1100
end BB6.H452""")
