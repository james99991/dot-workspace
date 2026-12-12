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
const {forward,backward}=require("./f368-first-birth.cjs");
const {specialize,decoder}=require("./f368-outer-preimage.cjs");
const adj={t:[[0,0,1],[2,2,5],[2,3,5],[2,4,5],[4,4,5],[5,5,5]],a:[false,false,false,false,true,false]};
const halt=minimize(specialize({t:[[0,0,0]],a:[false]},cap));
let base=g.allow;
for(const f of ["extended-fatal-guard","framed-connector-guard","late-double-k-framed-guard",
 "trailing-parametric-guard","pure-pair-left10-guard","phase-parser-guard","phase-paired-cut-guard"])
 base=minus(base,padded(require("./f368-"+f+".json")));
const dom=minus(minus(base,adj),halt);
const hazard=exactPre(and(base,adj),dom,cap).dfa;
A(accept(dom,seed));
console.log(JSON.stringify({base:base.t.length,dom:dom.t.length,hazard:hazard.t.length}));
console.log(JSON.stringify({back:backward({dom,hazard},cap,20)}));
for(const k of [3,5,8,12])
 try{console.log(JSON.stringify({front:forward({dom,hazard},k,cap,18,true,2)}));}
 catch(e){console.log(JSON.stringify({k,error:e.message}));}
