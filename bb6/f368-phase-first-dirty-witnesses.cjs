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
const cases=[];
for(const [L,R] of [
 ["10101","101011101010110101011101"],
 ["10101","1010111010101011101011101"],
 ["10101","101011101011101010110101010101011101010101"],
 ["","10101110101010101011010110101010101011101010101"]
]){
 for(const ray of [false,true]){
  const n=nfa(cap),s=n.id(),t=n.id();
  n.edge(s,[...R].reverse().join("")+"#0"+L,t);n.a[t]=true;
  if(ray){n.edge(t,"0",t);n.edge(t,"1",t);}
  const test=and(dom,minimize(determinize(n,[s],cap)));
  console.log(JSON.stringify({L,R,ray,back:backward({dom,hazard:test},cap,16)}));
 }
}
