"""Propose the 101-call tail connector over an arbitrary deep right bank."""
import json,sys
D=json.load(open(sys.argv[1]))
M=D["frames"]; S=D["schedule"]
assert len(M)==102 and [i for i,b in enumerate(S) if b=="1"]==[0,19,33,52,63,93]
initial=int(M[0]["right"][-1]["base"])
tail_tag=M[0]["right"][-1]["tags"]
assert len(tail_tag)==1
scale=4**(tail_tag[0]-7)
def front(r):
    j=next(i for i,t in enumerate(r) if t["tags"]==[7])
    assert r[j-1]==dict(tag="O",base="1",tags=[])
    return r[:j-1]
def toks(L):
    assert all(t["tags"]==[] for t in L)
    return "".join(f'(.{t["tag"]},{t["base"]})::' for t in L)
def price(i):
    tail=M[i]["right"][-2:]
    assert tail[0]==dict(tag="O",base="1",tags=[])
    assert tail[1]["tag"]=="W" and tail[1]["tags"]==tail_tag
    ans,rem=divmod(int(tail[1]["base"])-initial,scale)
    assert rem==0
    return ans
def frame(i):
    f=M[i]; less=price(i)
    tail="R" if less==0 else f"(clockSweep {less} R)"
    return f'⟨.{f["mode"]},'+toks(f["left"])+"[],"+toks(front(f["right"]))+"corePack "+tail+"⟩"
def core_at(i):
    a=M[i]; l=a["left"]; ri=front(a["right"]); ro=front(M[i+1]["right"])
    assert a["mode"]=="mBR" and l[0]["tag"]=="O" and l[0]["base"]=="2"
    assert [t["tag"] for t in ri[:4]]==["O","Z","O","W"] and ro[0]["tag"]=="W"
    sh=int(l[1]["base"])==0
    fee=2 if sh else 4
    if sh:
        assert l[2]["tag"]=="Z" and l[2]["base"]=="0" and l[3]["tag"]=="W"
        left=int(l[3]["base"]); remain=l[4:]
    else:
        left=int(l[1]["base"])-2;remain=l[2:]
    P=[int(t["base"]) for t in ri[5::2]]
    Q=[int(t["base"]) for t in ro[2::2]]
    p=int(ri[3]["base"]); u=int(ro[0]["base"])-1
    j=price(i); k=price(i+1)
    assert len(P)==len(Q) and k-j==fee*4**(len(P)+1)
    return fee, len(P), left, remain, p,u,P,Q,j,k
clocks=["n"]
for i,b in enumerate(S):
    if b=="0": clocks.append(clocks[-1]+"+1")
    else:
        f,k,*_=core_at(i)
        clocks.append(clocks[-1]+f"+{'coreCount' if f==4 else 'shortCount'} (R.length+{k})")
print('''import UnifiedMixedSuffix0
import H452ReserveTransport
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem tail101SweepZero (R : List Nat) : clockSweep 0 R=R := by
  induction R with
  | nil => rfl
  | cons c R ih => cases R <;> simp [clockSweep,ih]
''')
change=price(101)
assert change==188*4**7
print('''/-- The measured shallow canonical exit, with an arbitrary nonempty right bank. -/
theorem h452CanonicalTail101 {n : Nat} (R : List Nat)
    (B : ClockBudget '''+str(change)+''' R)
    (H : MacroAt n ''' + frame(0) + f''') :
    MacroAt (n+(3384*4^(R.length+6)-7)) {frame(101)} := by
  have NR : R≠[] := by intro Z; subst R; exact B
''')
for i,b in enumerate(S):
    prev="H" if i==0 else f"h{i}"
    time=clocks[i+1]
    if b=="0":
        print(f"  have h{i+1} : MacroAt ({time}) {frame(i+1)} := .next {prev} rfl")
        continue
    f,pct,a,L,p,u,P,Q,j,k=core_at(i)
    print(f'''  have B{i} : ClockBudget {f} (({p}::{P})++clockSweep {j} R) := by
    apply (dTwoFloorCoreBudgetPullback {j} {f} ({p}::{P}) R NR (by decide)).2
    exact ⟨by simp [dTwoFloorDepositBudget], clockBudgetMono (by decide : {k}≤{change}) R B⟩
  have C{i} := {'bH452MixedTallPrefix' if f==4 else 'bH452MixedShortPrefix'} {a} {p} {u} {j} {k} {pct} {P} {Q} R ({toks(L)}[]) NR B{i}
    (by decide +kernel) rfl rfl (by simpa only [corePack,List.cons_append,List.nil_append,tail101SweepZero] using {prev})
  have h{i+1} : MacroAt ({time}) {frame(i+1)} := by
    simpa only [corePack,List.cons_append,List.nil_append] using C{i}''')
print('''  have C0 := coreCount_formula (R.length+6)
  have C1 := coreCount_formula (R.length+7)
  have C2 := coreCount_formula (R.length+8)
  have S1 := shortCount_formula (R.length+7)
  have S2 := shortCount_formula (R.length+8)
  have E1 : 4^(R.length+7)=4^(R.length+6)*4 := by exact Nat.pow_succ 4 (R.length+6)
  have E2 : 4^(R.length+8)=4^(R.length+6)*16 := by exact Nat.pow_add 4 (R.length+6) 2
  rw [E1] at C1 S1
  rw [E2] at C2 S2
  have E : ('''+clocks[-1]+''') = n+(3384*4^(R.length+6)-7) := by omega
  rw [E] at h101
  exact h101

#print axioms h452CanonicalTail101
end BB6.H452''')
