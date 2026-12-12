"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const a=g.allow, stamp=[1,0,1,1,0,1,0,1,2,0,0,1,1], end=stamp.length, dead=end+1;
const t=Array.from({length:dead+1},(_,i)=>[0,1,2].map(b=>i===0&&b===0?0:
 i<end&&b===stamp[i]?i+1:i===end&&b<2?end:dead));
const out=t.map((_,i)=>i===end);
const rows=[],idx=new Map();
function row(v){
 const k=v.join(",");
 if(!idx.has(k)){idx.set(k,rows.length);rows.push({v,kids:null});}
 return idx.get(k);
}
const read=(t,q,w)=>w.reduce((s,b)=>t[s][b],q);
const roots=g.entries.map(([s,w])=>row([s,0,read(t,0,w)]));
for(const r of rows){
 const [s,p,q]=r.v;
 if(p===1){r.kids=[];continue;}
 if(g.final[s]&&a.a[p])A(!out[read(t,q,g.final[s])]);
 r.kids=g.edges[s].map(([s1,s2,w])=>row([s2,a.t[p][s1],read(t,q,w)]));
}
const list=(xs,f=String)=>"["+xs.map(f).join(",")+"]",array=(xs,f=String)=>"#"+list(xs,f),
 tuple=(...a)=>"⟨"+a.join(",")+"⟩";
const slices=Array.from({length:Math.ceil(rows.length/48)},(_,i)=>[48*i,Math.min(48,rows.length-48*i)]);
const chunks=slices.map(([a,n],i)=>`private theorem slice${i} :
    (List.range' ${a} ${n}).all (prunedRow allowed shortRay model rows)=true := by decide`).join("\n\n");
const ind=slices.map(([a,n])=>`List.range' ${a} ${n}`).join(" ++ ");
const thm=slices.map((_,i)=>"slice"+i).reverse().join(",");
process.stdout.write(`import F368PrunedProduct
import F368FatalProductCertificate

namespace BB6.F368.ShortRayCertificate
open BB6.F368.FiniteProduct
open BB6.F368.PrunedProduct
open BB6.F368.FatalProductCertificate (allowed model)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- ${rows.length} finite product rows; right exterior zeros are ignored.
def shortRay : DFA := ${tuple(array(t,x=>array(x)),array(out))}
def rows : Array Row := ${array(rows,r=>tuple(tuple(...r.v),list(r.kids)))}
def roots : List Nat := ${list(roots)}

${chunks}

private theorem indices : List.range rows.size = ${ind} := by decide

private theorem allChecked : (List.range rows.size).all (prunedRow allowed shortRay model rows)=true := by
  rw [indices]
  simp only [List.all_append,${thm},Bool.and_true]

private theorem rawCheck : prunedCheck allowed shortRay model rows roots=true := by
  unfold prunedCheck; rw [allChecked]; rfl

private theorem sink (b : Nat) (H : b∈[0,1,2]) : allowed.next 1 b=1 := by
  simp at H
  rcases H with rfl|rfl|rfl <;> rfl

theorem noShortRayOutput {s t : Nat} {pre ins outs after : List Nat}
    (entry : (s,pre)∈model.entries) (path : Follows model s ins outs t)
    (exit : model.exits.getD t none=some after)
    (alpha : ∀ b∈ins,b∈[0,1,2]) (root : allowed.accept (allowed.read 0 ins)=true) :
    shortRay.accept (shortRay.read 0 (pre++outs++after))=false :=
  prunedModelExclusion rawCheck sink rfl entry path exit alpha root

#print axioms noShortRayOutput
end BB6.F368.ShortRayCertificate
`);
