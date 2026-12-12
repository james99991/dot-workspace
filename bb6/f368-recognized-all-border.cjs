"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {nfa,determinize,product,complement,image}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord,accept,decoder,specialize}=require("./f368-outer-preimage.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const {transition}=require("./f368-replay.cjs"),{tape,sides}=require("./f368-two-sweep.cjs");
const raw=require("./f368-stop-graph.json"),cap=60000;
const alph="01#", n=nfa(cap);
raw.t.forEach(()=>n.id());
raw.t.forEach((v,p)=>v.forEach((qs,b)=>qs.forEach(q=>n.edge(p,alph[b],q))));
raw.a.forEach((yes,p)=>n.a[p]=yes);
const stop=minimize(determinize(n,raw.roots,cap));
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const minus=(a,b)=>and(a,complement(b));
const old=minimize(specialize({t:[[0,0,0]],a:[false]},cap));
const mismatch=minimize(product(old,stop,(a,b)=>a!==b));
A.equal(commonWord(g.allow,mismatch),null);
const seed="101#0"; A(!accept(stop,seed));
if(process.argv[2]==="classifier"){
 console.log(JSON.stringify({graph:raw.t.length,dfa:stop.t.length,independentClassifierAgreement:true}));
 process.exit(0);
}
function padded(d){
 const a=nfa(cap),s=a.id();d.t.forEach(()=>a.id());a.edge(s,"0",s);a.edge(s,"",1);
 const e=a.id();a.a[e]=true;a.edge(e,"0",e);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>a.edge(p+1,alph[b],q+1));if(d.a[p])a.edge(p+1,"",e);});
 return minimize(determinize(a,[s],cap));
}
let dom=g.allow;
const refinements=["extended-fatal-guard","framed-connector-guard","separator-j6-candidate",
 "short-halt-literal-guard","long19-fixed-right-guard"];
for(const f of refinements)dom=minus(dom,padded(require("./f368-"+f+".json")));
function box(r,l){
 const a=nfa(cap),s=a.id(),h=a.id();let q=s;
 for(let i=0;;i++){
  a.edge(q,'#',h);
  if(r===-1){for(const b of '01')a.edge(q,b,q);break;}
  if(i===r)break;
  const p=a.id();for(const b of '01')a.edge(q,b,p);q=p;
 }
 q=a.id();for(const b of '01')a.edge(h,b,q);
 for(let i=0;;i++){
  a.a[q]=true;
  if(l===-1){for(const b of '01')a.edge(q,b,q);break;}
  if(i===l)break;
  const p=a.id();for(const b of '01')a.edge(q,b,p);q=p;
 }
 return minimize(determinize(a,[s],cap));
}
const r=+process.argv[2],l=+process.argv[3];
const target=and(stop,box(r,l));
let gate=and(dom,target),seen=gate;
A(!accept(seen,seed));
console.error(JSON.stringify({l,r,start:gate.t.length,w:decoder(commonWord(seen,dom)||seed)}));
for(let d=0;d<12;d++){
 const p=and(dom,exactPre(gate,dom,cap).dfa), v=minus(p,seen);
 const witness=commonWord(v,dom);
 console.error(JSON.stringify({d,frontier:v.t.length,w:witness&&decoder(witness)}));
 A(!accept(v,seed));
 if(!witness){
  const norm=padded(seen);
  A.equal(commonWord(exactPre(seen,dom,cap).dfa,complement(norm)),null);
  A.equal(commonWord(image(minus(dom,norm),cap),norm),null);
  console.error(JSON.stringify({excluded:seen.t.length}));
  console.log(JSON.stringify(seen));process.exit(0);
 }
 seen=or(seen,v);gate=v;
}
throw Error("no closure");
