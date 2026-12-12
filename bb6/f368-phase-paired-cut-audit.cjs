"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {nfa,determinize,product,complement,image}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord,accept}=require("./f368-outer-preimage.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const cap=60000,alph="01#",seed="101#0";
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const minus=(a,b)=>and(a,complement(b));
function padded(d){
 const n=nfa(cap),s=n.id();d.t.forEach(()=>n.id());n.edge(s,"0",s);n.edge(s,"",1);
 const end=n.id();n.a[end]=true;n.edge(end,"0",end);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>n.edge(p+1,alph[b],q+1));if(d.a[p])n.edge(p+1,"",end);});
 return minimize(determinize(n,[s],cap));
}
let base=g.allow;
for(const f of ["extended-fatal-guard","framed-connector-guard","late-double-k-framed-guard",
 "trailing-parametric-guard","pure-pair-left10-guard","phase-parser-guard"])
 base=minus(base,padded(require("./f368-"+f+".json")));
const a=require("./f368-phase-terminal-width10-guard.json"),b=require("./f368-phase-gap-bounded-guard.json");
const combined=or(a,b),bad=padded(combined),safe=minus(base,bad);
A(accept(safe,seed));
A.equal(commonWord(exactPre(combined,base,cap).dfa,complement(bad)),null);
A.equal(commonWord(image(safe,cap),bad),null);
console.error(JSON.stringify({base:base.t.length,safe:safe.t.length,guard:combined.t.length,padded:bad.t.length}));
if(process.argv[2]==="json")console.log(JSON.stringify(combined));
