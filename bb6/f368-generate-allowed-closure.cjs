"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const allow=g.allow, sets=[], ids=new Map(), transitions=[], accepting=[];
const uniq=xs=>Array.from(new Set(xs)).sort((a,b)=>a-b);
function subset(xs){
 xs=uniq(xs);const k=xs.join(",");
 if(!ids.has(k)){ids.set(k,sets.length);sets.push(xs);}
 return ids.get(k);
}
// Positions: before, after, and original DFA state + 2.
function step(p,b){
 if(p===0)return (b===0?[0]:[]).concat([2+allow.t[0][b]]);
 if(p===1)return b===0?[1]:[];
 return [2+allow.t[p-2][b],...(b===0&&allow.a[p-2]?[1]:[])];
}
subset([0]);
for(const [i,s] of sets.entries()){
 accepting[i]=s.some(p=>p===1||p>=2&&allow.a[p-2]);
 transitions[i]=[0,1,2].map(b=>subset(s.flatMap(p=>step(p,b))));
}
const rows=[], indices=new Map();
function row(v){
 const k=v.join(",");
 if(!indices.has(k)){indices.set(k,rows.length);rows.push({v,kids:null});}
 return indices.get(k);
}
const read=(t,q,w)=>w.reduce((s,b)=>t[s][b],q);
const roots=g.entries.map(([s,w])=>row([s,0,read(transitions,0,w)]));
for(const r of rows){
 const [a,p,q]=r.v;
 if(p===1){r.kids=[];continue;}
 if(g.final[a]&&allow.a[p])A(accepting[read(transitions,q,g.final[a])]);
 r.kids=g.edges[a].map(([b,t,w])=>row([t,allow.t[p][b],read(transitions,q,w)]));
}
A(!allow.a[0]);
A(!allow.a[allow.t[0][0]]);
const list=(xs,f=String)=>"["+xs.map(f).join(",")+"]",array=(xs,f=String)=>"#"+list(xs,f),
 tuple=(...a)=>"⟨"+a.join(",")+"⟩";
function chunkProof(name, arr, term, by, stride){
 const sizes=Array.from({length:Math.ceil(arr.length/stride)},(_,i)=>[stride*i,Math.min(stride,arr.length-stride*i)]);
 const chunks=sizes.map(([a,n],i)=>`private theorem ${name}Slice${i} :
    (List.range' ${a} ${n}).all ${term}=true := by ${by}`).join("\n\n");
 const ind=sizes.map(([a,n])=>`List.range' ${a} ${n}`).join(" ++ ");
 const thm=sizes.map((_,i)=>name+"Slice"+i).reverse().join(",");
 return `${chunks}

private theorem ${name}Indices : List.range ${name}.size = ${ind} := by decide

private theorem ${name}Checked : (List.range ${name}.size).all ${term}=true := by
  rw [${name}Indices]
  simp only [List.all_append,${thm},Bool.and_true]
`;
}
const sem=q=>q===0?".before":q===1?".after":`(.body ${q-2})`;
const rowLean=r=>tuple(tuple(...r.v),list(r.kids));
const packedRows=array(rows,rowLean);
process.stdout.write(`import F368PaddingSound
import F368PrunedProduct
import F368FatalProductCertificate

namespace BB6.F368.AllowedClosure
open BB6.F368.FiniteProduct
open BB6.F368.PrunedProduct
open BB6.F368.FatalProductCertificate (allowed model)

set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def paddedAllowed : DFA := ${tuple(array(transitions,x=>array(x)),array(accepting))}
def outside : DFA := ⟨paddedAllowed.table,${array(accepting.map(a=>!a))}⟩

def subsets : Array (List PaddingSound.Pos) := ${array(sets,s=>list(s,sem))}
def states : Array Row := ${packedRows}
def roots : List Nat := ${list(roots)}

${chunkProof("subsets",sets,"(PaddingSound.rowCheck allowed paddedAllowed subsets)","decide",16)}
${chunkProof("states",rows,"(prunedRow allowed outside model states)","decide",48)}

private theorem outerCheck : prunedCheck allowed outside model states roots=true := by
  unfold prunedCheck
  rw [statesChecked]
  rfl

private theorem inputSink (b : Nat) (h : b∈[0,1,2]) : allowed.next 1 b=1 := by
  simp at h
  rcases h with rfl|rfl|rfl <;> rfl

theorem wordClosed {s : Nat} {before ins outs after : List Nat} {t : Nat}
    (entry : (s,before)∈model.entries) (path : Follows model s ins outs t)
    (exit : model.exits.getD t none=some after)
    (alpha : ∀ b∈ins,b∈[0,1,2]) (accepted : allowed.accept (allowed.read 0 ins)=true) :
    outside.accept (outside.read 0 (before++outs++after))=false :=
  prunedModelExclusion outerCheck inputSink rfl entry path exit alpha accepted

theorem subsetProof : PaddingSound.AllRows allowed paddedAllowed subsets :=
  fun i I => List.all_eq_true.mp subsetsChecked i (List.mem_range.mpr I)

theorem paddedMeaning {w : List Nat} (alpha : ∀ b∈w,b∈[0,1,2])
    (accepted : paddedAllowed.accept (paddedAllowed.read 0 w)=true) :
    ∃ i j u, w=PaddingSound.zeros i++u++PaddingSound.zeros j ∧
      allowed.accept (allowed.read 0 u)=true :=
  PaddingSound.paddingSound subsetProof rfl (by decide) alpha accepted

#print axioms wordClosed
#print axioms paddedMeaning
end BB6.F368.AllowedClosure
`);
