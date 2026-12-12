"use strict";
const A=require("node:assert/strict");
const {graph}=require("./f368-fatal-product-graph.cjs");
const g=graph(), N=g.states.length;
const wire=d=>{
 if(d==="C")return ".copy";
 if(d==="H")return ".halt";
 if(d==="N")return ".start";
 if(d==="N0")return ".z";
 if(d==="N01")return ".zo";
 if(d.startsWith("N"))return null;
 const t={P:"p",Q:"q",S:"s"}[d[0]],p={"":"e",0:"z",1:"o","00":"zz","01":"zo",10:"oz"}[d.slice(1)];
 A(t&&p,d);
 return `(.active .${t} .${p})`;
};
const symbolic=([tag,count,last,d])=>{
 if(tag==="O")return ".far";
 const s=wire(d);
 if(s===null)return null;
 if(tag==="L")return `(.left ${s})`;
 if(tag==="M")return `(.head ${s})`;
 A(tag==="S"||tag==="V",tag);
 return `(.${tag==="S"?"starter":"datum"} ${count} ${last==="1"} ${s})`;
};
const decode=g.states.map(s=>{let v=symbolic(s);return v===null?"none":"some "+v;});
A.equal(decode[0],"some .far");
A(g.entries.some(([i,w])=>i===0&&w.join()==="0,0"));
const slices=Array.from({length:Math.ceil(N/8)},(_,i)=>[8*i,Math.min(8,N-8*i)]);
const chunks=slices.map(([a,n],i)=>`private theorem slice${i} :
    (List.range' ${a} ${n}).all (rowOK model decode)=true := by decide`).join("\n\n");
const ind=slices.map(([a,n])=>`List.range' ${a} ${n}`).join(" ++ ");
const thm=slices.map((_,i)=>"slice"+i).reverse().join(",");
process.stdout.write(`import F368SymbolicOuter
import F368FatalProductCertificate

namespace BB6.F368.BufferedTable
open BB6.F368.SymbolicOuter
open BB6.F368.FiniteProduct
open BB6.F368.FatalProductCertificate

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def decode : Array (Option Outer) := #[${decode.join(",")}]

${chunks}

private theorem indices : List.range decode.size = ${ind} := by decide

private theorem allChecked : (List.range decode.size).all (rowOK model decode)=true := by
  rw [indices]
  simp only [List.all_append,${thm},Bool.and_true]

theorem numericRows : AllRows model decode :=
  fun i I => List.all_eq_true.mp allChecked i (List.mem_range.mpr I)

theorem rootDecode : decode.getD 0 none=some .far := rfl
theorem rootEntry : (0,[0,0])∈model.entries := by decide

/-- A symbolic successful packed episode is covered by the exact
finite-product check; no support from the generator is assumed. -/
theorem symbolicAllowedAvoidsForbidden {ins outs more : List Nat} {s : Outer}
    (path : Path .far ins outs s) (endWord : finish s=some more)
    (accepted : allowed.accept (allowed.read 0 ins)=true) :
    forbiddenPadded.accept (forbiddenPadded.read 0 ([0,0]++outs++more))=false := by
  obtain ⟨j,J,P⟩ := numericPath numericRows rootDecode path
  exact noSuccessfulAllowedToFatal rootEntry P (numericFinish numericRows J endWord) accepted

#print axioms numericRows
#print axioms symbolicAllowedAvoidsForbidden
end BB6.F368.BufferedTable
`);
