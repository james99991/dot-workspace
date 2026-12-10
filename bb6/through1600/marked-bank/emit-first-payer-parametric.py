"""Propose a finite shallow connector with a variable-length deep right bank."""
import json,sys
D=json.load(open(sys.argv[1]))
M=D["frames"]; S=D["schedule"]
assert len(M)==35 and S=="0000000100000001000000000000000000"
def toks(L):
    assert all(t["tags"]==[] for t in L)
    return "".join(f'(.{t["tag"]},{t["base"]})::' for t in L)
def suffix(i):
    return "R" if i<=7 else "(clockSweep 16384 R)" if i<=15 else "(clockSweep 32768 R)"
def price(i):
    return "0" if i<=7 else "16384" if i<=15 else "32768"
def frame(i):
    f=M[i]; r=f["right"]; tail=r[-2:]
    assert tail[0]==dict(tag="O",base="1",tags=[])
    assert tail[1]==dict(tag="W",base=str(1+int(price(i))),tags=[7])
    left=toks(f["left"])+"[]"
    right=toks(r[:-2])+"corePack "+suffix(i)
    return f'⟨.{f["mode"]},{left},{right}⟩'
clocks=["n"]
for b in S:
    clocks.append(clocks[-1]+("+1" if b=="0" else "+coreCount (R.length+5)"))
print('''import UnifiedMixedSuffix0
import H452ReserveTransport
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem firstPayerSweepZero (R : List Nat) : clockSweep 0 R=R := by
  induction R with
  | nil => rfl
  | cons c R ih => cases R <;> simp [clockSweep,ih]
''')
print('''/-- The measured shallow first-payer entry, over an arbitrary nonempty right bank. -/
theorem h452FirstPayerRepairConnector {n : Nat} (R : List Nat)
    (B : ClockBudget 32768 R)
    (H : MacroAt n ''' + frame(0) + f''') :
    MacroAt (n+2*coreCount (R.length+5)+32) {frame(34)} := by
  have NR : R≠[] := by intro Z; subst R; exact B
''')
for i,b in enumerate(S):
    prev="H" if i==0 else f"h{i}"
    time=clocks[i+1]
    if b=="0":
        print(f"  have h{i+1} : MacroAt ({time}) {frame(i+1)} := .next {prev} rfl")
        continue
    L=M[i]["left"]; ri=M[i]["right"][:-2]; ro=M[i+1]["right"][:-2]
    assert [t["tag"] for t in ri[:4]]==["O","Z","O","W"]
    assert ro[0]["tag"]=="W" and L[1]["tag"]=="W" and int(L[1]["base"])>=2
    P=[int(t["base"]) for t in ri[5::2]]
    Q=[int(t["base"]) for t in ro[2::2]]
    a=int(L[1]["base"])-2
    p=int(ri[3]["base"])
    u=int(ro[0]["base"])-1
    j=price(i); k=price(i+1)
    assert len(P)==len(Q)==5
    print(f'''  have B{i} : ClockBudget 4 (({p}::{P})++clockSweep {j} R) := by
    apply (dTwoFloorCoreBudgetPullback {j} 4 ({p}::{P}) R NR (by decide)).2
    exact ⟨by simp [dTwoFloorDepositBudget], clockBudgetMono (by decide : {k}≤32768) R B⟩
  have C{i} := bH452MixedTallPrefix {a} {p} {u} {j} {k} 5 {P} {Q} R ({toks(L[2:])}[]) NR B{i}
    (by decide +kernel) rfl rfl (by simpa only [corePack,List.cons_append,List.nil_append,firstPayerSweepZero] using {prev})
  have h{i+1} : MacroAt ({time}) {frame(i+1)} := by
    simpa only [corePack,List.cons_append,List.nil_append] using C{i}''')
print('''  have E : ('''+clocks[-1]+''') = n+2*coreCount (R.length+5)+32 := by omega
  rw [E] at h34
  exact h34

/-- Net repair clock, expressed in the number of rails inspected by one tall core. -/
theorem h452FirstPayerRepairClock (R : List Nat) :
    2*coreCount (R.length+5)+32 = 144*4^(R.length+5)-6 := by
  have E := coreCount_formula (R.length+5)
  omega

/-- After the connector, the short guard on the deep bank is equivalent
to the original tall guard on that bank. The shallow guards are separate. -/
theorem h452FirstPayerGateTransport (R : List Nat) :
    ClockBudget 32768 (clockSweep 32768 R) ↔ ClockBudget 65536 R := by
  exact dTwoClockBudgetSweepIff 32768 32768 R (by decide)

theorem h452FirstPayerUniformQuotients (R : List Nat)
    (B : ClockBudget 32768 R) :
    bClockReserves 7 (clockSweep 32768 R) =
      bClockQuotientSweep 2 (bClockReserves 7 R) :=
  h452BClockSweepQuotients 2 7 R B

#print axioms h452FirstPayerRepairConnector
#print axioms h452FirstPayerRepairClock
#print axioms h452FirstPayerGateTransport
#print axioms h452FirstPayerUniformQuotients
end BB6.H452''')
