"""Generate the root join for the shallow left context, leaving deepRoot opaque."""
import json,re,sys
from pathlib import Path
src=json.loads(Path(sys.argv[1]).read_text())
k=int(sys.argv[2])
name=sys.argv[3]
assert 0<k<=164 and re.fullmatch(r'Context[A-Za-z]*\d+',name)
a=src['start']
data=a['left'][:3+2*k]
assert [x['tag'] for x in data[:3]]==['O','W','Z']
tail=data[3::2][::-1]
assert all(x['tag']=='W' for x in tail)
assert all(x['tag']=='Z' and x['base']=='1' and not x['tags'] for x in data[4::2])
i=1293-k
print(f"""import H452Rooted2592SymbolicSeed
import H452{name}
namespace BB6.H452.Symbolic
set_option exponentiation.threshold 4096
set_option maxHeartbeats 0
set_option maxRecDepth 65536
private def rails (s n : Nat) : List Rail :=
  (List.range' s n).map (fun i => (rootedWidth i - 1,seedNames i))
private theorem railsAppend (s m n : Nat) :
    rails s m ++ rails (s+m) n = rails s (m+n) := by
  unfold rails
  rw [←List.map_append,List.range'_append_1]
private def deepRoot : SL :=
  symbolicStack (rails 0 {i}).reverse [(.W,1,[]),(.O,1,[])]
private theorem stackAppend (a b : List Rail) (u : SL) :
    symbolicStack (a++b) u=symbolicStack a (symbolicStack b u) := by
  induction a with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨w,vs⟩ := h
    simp only [List.cons_append,symbolicStack,ih]
private theorem rootSplit : storedDepths 1293 rootedWidth seedNames = rails 0 {i} ++ rails {i} {k} := by
  unfold storedDepths
  rw [List.range_eq_range']
  exact (railsAppend 0 {i} {k}).symm
""")
if k<=16: step=k
else: step=16
acc=None
for j in range(0,k,step):
    c=tail[j:j+step]; n=len(c); p=i+j
    values=',\n'.join(f"({int(x['base'])},["+','.join(str(int(t)) for t in x['tags'])+"])" for x in c)
    print(f"private def block{j} : List Rail := [\n{values}\n]")
    print(f"private theorem blockEq{j} : rails {p} {n} = block{j} := by decide +kernel")
    if j==0:
        print(f"private def literalTop{n} := block0")
        print(f"private theorem topEq{n} : rails {i} {n}=literalTop{n} := blockEq0")
    else:
        print(f"private def literalTop{j+n} := literalTop{j} ++ block{j}")
        print(f"""private theorem topEq{j+n} : rails {i} {j+n}=literalTop{j+n} := by
  calc
    rails {i} {j+n} = rails {i} {j} ++ rails {p} {n} := (railsAppend {i} {j} {n}).symm
    _ = literalTop{j+n} := by rw [topEq{j},blockEq{j}]; rfl""")

h=int(data[1]['base'])
print(f"""
private theorem headSame : (1179136*4^1290+4824759-1 : Nat) = {h} := by decide +kernel
private theorem rightSame :
    [(.W,1,[]),(.O,1,[]),(.W,4^1296-1,[]),(.O,1,[]),(.W,9,[])] = {name}Start.R := by decide +kernel
private theorem exposedStart (u : SL) :
    (⟨.mEL,(.O,2,[])::(.W,{h},[])::(.Z,1,[])::symbolicStack literalTop{k}.reverse u,
       {name}Start.R⟩ : SymConfig) = addLeftContext u {name}Start := rfl

theorem seedIs{name} : seed = addLeftContext deepRoot {name}Start := by
  unfold seed donorFrame
  rw [rootSplit,List.reverse_append,stackAppend,topEq{k},headSame,rightSame]
  exact exposedStart _

theorem blankH452Through{name} :
    ∃ n e, 10^784≤n ∧ MacroAt (n+{int(src['elapsed'])}) (interp e (addLeftContext deepRoot {name}Done)) := by
  obtain ⟨n,e,T,At⟩ := blankH452HasSymbolicSeed
  rw [seedIs{name}] at At
  exact ⟨n,e,T,{name}Sound deepRoot e n At⟩

#print axioms blankH452Through{name}
end BB6.H452.Symbolic
""")
