"use strict";
const {graph}=require("./f368-fatal-product-graph.cjs");
const g=graph(),list=(xs,f=String)=>"["+xs.map(f).join(",")+"]",array=(xs,f=String)=>"#"+list(xs,f),
  pair=(a,b)=>"("+a+","+b+")",tuple=(...a)=>"⟨"+a.join(",")+"⟩";
const dfa=d=>tuple(array(d.t,x=>array(x)),array(d.a));
const row=r=>tuple(tuple(...r.v),list(r.kids));
const edge=([b,q,w])=>tuple(b,list(w),q);
const model=tuple(list(g.entries,([s,w])=>pair(s,list(w))),array(g.edges,es=>list(es,edge)),
  array(g.final,w=>w===null?"none":"some "+list(w)));
const chunks=Array.from({length:Math.ceil(g.rows.length/64)},(_,i)=>[64*i,Math.min(64,g.rows.length-64*i)]);
const chunkChecks=chunks.map(([a,n],i)=>`private theorem rows${i} :
    (List.range' ${a} ${n}).all (rowCheck allowed forbiddenPadded model rows)=true := by decide`).join("\n\n");
const listChunks=chunks.map(([a,n])=>`List.range' ${a} ${n}`).join(" ++ ");
const rewrites=chunks.slice(0,-1).reverse().map((_,j)=>`rows${chunks.length-2-j}`).join(",");
process.stdout.write(`import F368FiniteProduct

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace BB6.F368.FatalProductCertificate
open BB6.F368.FiniteProduct

def allowed : DFA := ${dfa(g.allow)}
def forbiddenPadded : DFA := ${dfa(g.out)}
def model : Model := ${model}
def rows : Array Row := ${array(g.rows,row)}
def roots : List Nat := ${list(g.roots)}

${chunkChecks}

private theorem rootCheck : zipped rows model.entries roots (start forbiddenPadded)=true := by decide

private theorem indices : List.range rows.size = ${listChunks} := by decide

theorem rowsCheck : check allowed forbiddenPadded model rows roots=true := by
  unfold check
  rw [rootCheck,Bool.true_and,indices]
  simp only [List.all_append,${rewrites},rows${chunks.length-1},Bool.and_true]

/-- Kernel-checked exclusion for the fixed packed transducer.
The separate bridge to literal F368 runs is not assumed here. -/
theorem noSuccessfulAllowedToFatal
    {s : Nat} {before ins outs after : List Nat} {t : Nat}
    (entry : (s,before)∈model.entries) (path : Follows model s ins outs t)
    (exit : model.exits.getD t none=some after)
    (accepted : allowed.accept (allowed.read 0 ins)=true) :
    forbiddenPadded.accept (forbiddenPadded.read 0 (before++outs++after))=false :=
  checkedModelExclusion rowsCheck entry path exit accepted

#print axioms rowsCheck
#print axioms noSuccessfulAllowedToFatal
end BB6.F368.FatalProductCertificate
`);
