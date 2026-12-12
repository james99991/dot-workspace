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
const n=nfa(cap),s=n.id(),r=n.id(),t=n.id();
n.edge(s,"101110101110",r);
n.edge(r,"101010",r);
n.edge(r,"10101#0011",t);
let q=t;n.a[q]=true;
for(let i=3;i<10;i++){
 const j=n.id();
 n.edge(q,"0",j);n.edge(q,"1",j);n.a[j]=true;q=j;
}
const target=and(base,minimize(determinize(n,[s],cap)));
let closed=target,layer=target;
const sizes=[target.t.length];
for(let step=0;step<2;step++){
 layer=minus(exactPre(layer,base,cap).dfa,closed);
 A.notEqual(commonWord(layer,base),null);
 closed=or(closed,layer);
 sizes.push(layer.t.length);
}
const guard=padded(closed),safe=minus(base,guard);
A(accept(safe,seed));
A.equal(commonWord(target,safe),null);
A.equal(commonWord(exactPre(closed,base,cap).dfa,complement(guard)),null);
A.equal(commonWord(image(safe,cap),guard),null);
console.error(JSON.stringify({base:base.t.length,sizes,closed:closed.t.length,padded:guard.t.length,safe:safe.t.length}));
if(process.argv[2]==="json")console.log(JSON.stringify(closed));
