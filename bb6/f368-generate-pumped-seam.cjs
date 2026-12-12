"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const a=g.allow;
const {nfa,determinize,product,complement,image}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord}=require("./f368-outer-preimage.cjs");
function language(pad){
 const f=nfa(3000),s=f.id(),loop=f.id(),end=f.id();
 if(pad)f.edge(s,"0",s);
 for(const [m,b] of [[2,1],[3,1],[4,2]])f.edge(s,"10".repeat(m)+"110".repeat(b),loop);
 f.edge(loop,"110",loop);
 f.edge(loop,"10101#01",end);
 f.a[end]=true;
 for(const b of ["0","1"])f.edge(end,b,end);
 return minimize(determinize(f,[s],3000));
}
const canonical=language(false);
const meet=(u,v)=>minimize(product(u,v,(x,y)=>x&&y));
const canonicalAllowed=meet(canonical,a);
const stop=meet(a,minimize(require("./f368-outer-preimage.cjs").specialize({t:[[0,0,0]],a:[false]},10000)));
A.equal(commonWord(canonicalAllowed,complement(stop)),null);
A.equal(commonWord(image(a,10000),canonicalAllowed),null);
// The exact canonical output image also checks completeness of the
// three strips within this two-parameter ribbon, not just soundness.
const r=nfa(3000),rs=r.id(),ra=r.id(),rq=r.id(),re=r.id();
r.edge(rs,"1010",ra);r.edge(ra,"10",ra);
r.edge(ra,"110",rq);r.edge(rq,"110",rq);r.edge(rq,"10101#01",re);
r.a[re]=true;for(const b of ["0","1"])r.edge(re,b,re);
const allRibbon=meet(a,minimize(determinize(r,[rs],3000)));
const missing=meet(allRibbon,complement(image(a,10000)));
A.equal(commonWord(missing,complement(canonicalAllowed)),null);
A.equal(commonWord(canonicalAllowed,complement(missing)),null);
const target=language(true),t=target.t,out=target.a;
const rows=[],idx=new Map();
function row(v){
 const k=v.join(",");
 if(!idx.has(k)){idx.set(k,rows.length);rows.push({v,kids:null});}
 return idx.get(k);
}
const read=(t,q,w)=>w.reduce((s,b)=>t[s][b],q);
const cycle=[1,1,0],token=[1,0,1,0,1,2,0,1];
const starts=[[2,1],[3,1],[4,2]].map(([m,b])=>read(t,0,[..."10".repeat(m)+"110".repeat(b)].map(Number)));
if(process.env.F368_REPORT)console.error(JSON.stringify({starts,loop:starts.map(s=>read(t,s,cycle)),token:starts.map(s=>read(t,s,token)),targetStates:t.length}));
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
    (List.range' ${a} ${n}).all (prunedRow allowed pumpRay model rows)=true := by decide`).join("\n\n");
const ind=slices.map(([a,n])=>`List.range' ${a} ${n}`).join(" ++ ");
const thm=slices.map((_,i)=>"slice"+i).reverse().join(",");
process.stdout.write(`import F368PrunedProduct
import F368FatalProductCertificate

namespace BB6.F368.PumpedSeamCertificate
open BB6.F368.FiniteProduct
open BB6.F368.PrunedProduct
open BB6.F368.FatalProductCertificate (allowed model)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- ${rows.length} finite product rows; right exterior zeros are ignored.
def pumpRay : DFA := ${tuple(array(t,x=>array(x)),array(out))}
def rows : Array Row := ${array(rows,r=>tuple(tuple(...r.v),list(r.kids)))}
def roots : List Nat := ${list(roots)}

${chunks}

private theorem indices : List.range rows.size = ${ind} := by decide

private theorem allChecked : (List.range rows.size).all (prunedRow allowed pumpRay model rows)=true := by
  rw [indices]
  simp only [List.all_append,${thm},Bool.and_true]

private theorem rawCheck : prunedCheck allowed pumpRay model rows roots=true := by
  unfold prunedCheck; rw [allChecked]; rfl

private theorem sink (b : Nat) (H : b∈[0,1,2]) : allowed.next 1 b=1 := by
  simp at H
  rcases H with rfl|rfl|rfl <;> rfl

theorem noPumpRayOutput {s t : Nat} {pre ins outs after : List Nat}
    (entry : (s,pre)∈model.entries) (path : Follows model s ins outs t)
    (exit : model.exits.getD t none=some after)
    (alpha : ∀ b∈ins,b∈[0,1,2]) (root : allowed.accept (allowed.read 0 ins)=true) :
    pumpRay.accept (pumpRay.read 0 (pre++outs++after))=false :=
  prunedModelExclusion rawCheck sink rfl entry path exit alpha root

#print axioms noPumpRayOutput
end BB6.F368.PumpedSeamCertificate
`);
