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

dom=minus(dom,padded(require('./f368-all-stop-right16-guard.json')));
const hit=and(dom,stop);
function side(x,L=null,prefix=false){
 const a=nfa(cap),s=a.id(),i=a.id(),e=a.id();
 for(const b of '01')a.edge(s,b,s);
 a.edge(s,'#'+x+(L??''),e);a.a[e]=true;
 if(L===null||prefix)for(const b of '01')a.edge(e,b,e);
 return minimize(determinize(a,[s],cap));
}

function pattern(seq){
 const a=nfa(cap),s=a.id(),e=a.id();let q=s;
 for(const [w,loop] of [...seq].reverse()){
  const p=a.id(),v=[...w].reverse().join('');
  if(loop){a.edge(q,v,q);a.edge(q,'',p);}else a.edge(q,v,p);
  q=p;
 }
 a.edge(q,'#0',e);a.a[e]=true;for(const z of '01')a.edge(e,z,e);
 return minimize(determinize(a,[s],cap));
}
function audit(candidate,target){
 const bad=padded(candidate),allowed=minus(dom,bad);
 A(accept(allowed,seed));A.equal(commonWord(target,allowed),null);
 A.equal(commonWord(image(allowed,cap),bad),null);
 A.equal(commonWord(exactPre(candidate,dom,cap).dfa,complement(bad)),null);
 const read=(z,q,w)=>w.reduce((s,b)=>z.t[s][b],q);
 const rows=[],index=new Map();
 function id(v){const k=v.join();if(!index.has(k)){index.set(k,rows.length);rows.push(v);}return index.get(k);}
 for(const [q,pre] of g.entries)id([q,0,read(bad,0,pre)]);
 let checks=0,edges=0,dead=0;
 for(const [t,i,o] of rows){
  if(!allowed.a[i]&&allowed.t[i].every(v=>v===i)){dead++;continue;}
  if(g.final[t]&&allowed.a[i]){A(!bad.a[read(bad,o,g.final[t])]);checks++;}
  for(const [b,q,w] of g.edges[t]){id([q,allowed.t[i][b],read(bad,o,w)]);edges++;}
 }
 const residual=commonWord(and(allowed,stop),allowed);
 return {bad:candidate.t.length, pad:bad.t.length,allowed:allowed.t.length,rows:rows.length,checks,edges,dead,
  residual:residual&&decoder(residual)};
}


function close(target) {
 let at=and(dom,target), seen=at;
 for(let i=0;i<8;i++){
  const p=and(dom,exactPre(at,dom,cap).dfa), v=minus(p,seen);
  if(commonWord(v,dom)===null)return seen;
  A(!accept(v,seed));at=v;seen=or(seen,v);
 }
 throw Error("not closed");
}
const hard=or(side('0','01101'),side('0','011001')), hitSmall=and(hit,box(-1,6));
const P=['101',false],A1=['01',true],K=['011101',true],K1=['011101',false];
const s1=pattern([P,K,A1]),s2=pattern([P,A1,K1,A1]);
const structur=or(s1,s2);
const shortTarget=minus(hitSmall,minus(hard,structur));
const {directImage,singleton}=require("./f368-regular-quotient.cjs");
for(const f of ["left-shards-guard","left-shards-packet-guard"])
 dom=minus(dom,padded(require("./f368-"+f+".json")));
const ray=(b,step)=>pattern([P,["01",false],K1,K1,["01".repeat(3*b),false],["01".repeat(3*step),true]]);
const D=(b,step)=>and(and(and(dom,stop),hard),ray(b,step));
function samples(d,k=3){
 const a=[];
 for(let i=0;i<k;i++){const w=commonWord(d,dom);if(w===null)break;a.push(decoder(w));d=minus(d,singleton(w));}
 return a;
}
function scan(b,j,lim){
 let at=D(b,j),seen=at;
 console.log({b,j,initial:at.t.length,samples:samples(at,1)});
 for(let i=0;i<lim;i++){
  const p=exactPre(at,dom,cap).dfa, v=minus(p,seen);
  console.log({depth:i+1,v:v.t.length,samples:samples(v,2)});
  if(commonWord(v,dom)===null)return {done:true,seen};
  A(!accept(v,seed));at=v; seen=or(seen,v);
 }
 return {done:false};
}
for(const [b,j,lim] of (process.argv[2]==="shards"?[[0,2,12],[1,2,12],[0,3,12],[1,3,12],[2,3,12]]:[[0,1,16],[0,0,9],[1,0,9],[2,0,9],[3,0,9],[4,0,9]])){
 try{const res=scan(b,j,lim); console.log({b,j,done:res.done,...res.done?{audit:audit(res.seen,D(b,j))}:{}});}
 catch(e){if(!/cap/.test(e.message))throw e;console.log({b,j,error:e.message});}
}
