"""Generate Lean proposals for the 145 ordinary returns after the 2^786 root."""
import json
import os
from pathlib import Path
import sys

root = json.loads(Path(sys.argv[1]).read_text().splitlines()[-1])
s = root["s"]
n = int(s["r"][2][1])
t = int(root["i"])
head, *widths, w2 = [int(w) for k,w in s["l"] if k == "W"]
assert n == 2**786 and w2 == 2 and len(widths) == 390
print("""import H452LaterDepletionLinked
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 4096
local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance
private theorem ordinary786Cast {n m : Nat} {s t : Config} (H : MacroAt n s)
    (ht : n=m) (hc : s=t) : MacroAt m t := ht ▸ hc ▸ H
""")
cuts = (0, 15, 30, 45, 60, 75, 90, 105, 120, 135, 145)
for i in range(146):
    assert n == 4**(len(widths)+3)
    if i in cuts:
        print(f"def dTwoOrdinary786P{i} : DTwoArithmetic := ⟨{t},{head},{widths}⟩")
    fail = [j for j,v in enumerate(widths,1) if 4*v<19*(n//4**(j+1))+8 or v%2!=0]
    if i == 145:
        assert fail == [146] and n == 2**1076
        break
    charge = n//4 + (1039*n//8-775823)//3
    assert head>=charge and head%2==1 and not fail
    t += 29988*n+84*(len(widths)+2)+137250930
    widths = [head+2-charge] + [v-7*(n//4**(j+1))//2 for j,v in enumerate(widths,1)]
    n *= 4
    head = 2303*n//8+4824759

endpoint = os.environ.get("H452_ENDPOINT_FILE")
if endpoint:
    words=[head,*widths,2]
    donor={"q":4,"l":[["O","3"]]+[u for i,w in enumerate(words) for u in
        ([["W",str(w)],["Z","2"]] if i+1<len(words) else [["W",str(w)]])]+[["O","2"]],
        "r":[["W","2"],["O","2"],["W",str(n)],["O","2"],["W","10"]]}
    Path(endpoint).write_text(json.dumps({"i":str(t),"s":donor})+"\n")
for a,b in zip(cuts,cuts[1:]):
    print(f"private theorem dTwoOrdinary786K{a} : dTwoCheckedOrdinaryRun {b-a} dTwoOrdinary786P{a}=some dTwoOrdinary786P{b} := by decide +kernel")
print(f"""theorem blankH452Through1076 : MacroAt {t} dTwoOrdinary786P145.config := by
  have P0 : MacroAt dTwoOrdinary786P0.time dTwoOrdinary786P0.config :=
    ordinary786Cast blankH452Through786 (by decide +kernel) (by decide +kernel)""")
for a,b in zip(cuts,cuts[1:]):
    print(f"  have P{b} := dTwoCheckedOrdinaryRun_sound {b-a} dTwoOrdinary786P{a} dTwoOrdinary786P{b} dTwoOrdinary786K{a} P{a}")
print("  exact ordinary786Cast P145 (by decide +kernel) rfl")
print("#print axioms blankH452Through1076\nend BB6.H452")
