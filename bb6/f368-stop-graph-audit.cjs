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
const result={graph:raw.t.length,dfa:stop.t.length,independentClassifierAgreement:true,steps:[]};
for(let i=0;i<8;i++){
 const h=commonWord(dom,stop),w=h&&decoder(h);
 if(!w){result.steps.push({i,states:dom.t.length,stop:null});break;}
 const c=tape(w.x,w.L,w.R);while(transition(c)&&c.ticks<=100000);
 A(c.ticks<=100000 && c.q===3 && sides(c).x==="1");
 result.steps.push({i,states:dom.t.length,w,clock:c.ticks});
 try {
  const out=image(dom,cap);
  const old=dom;dom=and(old,or(out,padded(minimize(single(seed)))));
  A(accept(dom,seed));
  if(commonWord(minus(old,dom),old)===null)break;
 } catch(e){if(!/cap/.test(e.message))throw e;result.cap=e.message;break;}
}
function single(w){
 const q=nfa(cap),s=q.id(),e=q.id();q.edge(s,w,e);q.a[e]=true;
 return determinize(q,[s],cap);
}
console.log(JSON.stringify(result,null,2));
