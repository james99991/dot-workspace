"""Link H452's two exact repairs and the ordinary returns from the certified scale-1100 boundary."""
import json
from pathlib import Path
import sys
rows=[json.loads(x) for x in Path(sys.argv[1]).read_text().splitlines()]
assert len(rows)==5
modes = {0: "mAR", 1: "mBR", 2: "mCL", 4: "mEL", 5: "mFL"}
def stack(xs):
    return "[" + ",".join(f"(.{tag},{int(width)-1})" for tag, width in xs) + "]"

print("import H452Through1100Linked")
for j in range(18):
    print(f"import H452Through1644Batch{j}")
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

def arithmetic(row):
    w=[int(v) for tag,v in row["s"]["l"] if tag=="W"]
    assert w[-1]==2 and 4**(len(w)+1)==int(row["s"]["r"][2][1])
    return f"⟨{int(row['i'])},{w[0]},["+",".join(map(str,w[1:-1]))+"]⟩"
for i in range(1,len(rows)):
    print(f"def dTwo1644Data{i} : DTwoArithmetic := "+arithmetic(rows[i]))

for first, last, where, label, prev in [
    (0,8,1,"1094","blankH452Through1100"),
    (8,18,3,"1278","blankH452Through1288"),
]:
    def jul(j):
        return f"through1644Part{j}"
    print(f"theorem blankH452Through{label} : MacroAt dTwo1644Data{where}.time dTwo1644Data{where}.config := by")
    for j in range(first,last):
        print(f"  have P{j} := {jul(j)} (lateCast {prev} (by decide +kernel) (by decide +kernel))")
        prev=f"P{j}"
    print(f"  exact lateCast {prev} (by decide +kernel) (by decide +kernel)")
    print(f"#print axioms blankH452Through{label}")
    if label=="1094":
        print("""theorem blankH452Through1288 : MacroAt dTwo1644Data2.time dTwo1644Data2.config :=
  dTwoCheckedOrdinaryRun_sound 97 _ _ (by decide +kernel) blankH452Through1094
#print axioms blankH452Through1288""")
print("""theorem blankH452Through1644 : MacroAt dTwo1644Data4.time dTwo1644Data4.config :=
  dTwoCheckedOrdinaryRun_sound 183 _ _ (by decide +kernel) blankH452Through1278
#print axioms blankH452Through1644
end BB6.H452""")
