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
const {singleton,directImage}=require("./f368-regular-quotient.cjs");
for(const f of ["left-shards-guard","left-shards-packet-guard"])
 dom=minus(dom,padded(require("./f368-"+f+".json")));
function project(d,k,kind){
 const n=nfa(cap*2), todo=[], cache=new Map();
 const prev=d.t.map(()=>[]), live=new Set(), queue=[];
 d.t.forEach((v,p)=>[v[0],v[1]].forEach(q=>prev[q].push(p)));
 d.a.forEach((v,p)=>{if(v){live.add(p);queue.push(p);}});
 for(const q of queue)for(const p of prev[q])if(!live.has(p)){live.add(p);queue.push(p);}
 const tail=n.id();n.a[tail]=true;for(const b of "01")n.edge(tail,b,tail);
 function id(q,j){
  const key=q+","+j;
  if(!cache.has(key)){cache.set(key,n.id());todo.push([q,j,cache.get(key)]);}
  return cache.get(key);
 }
 const root=id(0,-2);
 for(const [q,j,v] of todo){
  if(j===-2){for(const [x,b] of [...alph].entries())n.edge(v,b,id(d.t[q][x],x===2?-1:-2));}
  else if(j===-1){for(const [x,b] of [..."01"].entries())n.edge(v,b,id(d.t[q][x],0));}
  else if(j===k){if(live.has(q))n.edge(v,"",tail);}
  else {if(d.a[q])n.a[v]=true;for(const [x,b] of [..."01"].entries())n.edge(v,b,id(d.t[q][x],j+1));}
 }
 return minimize(determinize(n,[root],cap));
}
const k=+(process.argv[2]??0);A(Number.isInteger(k)&&k>=0&&k<=12);let d=dom;
for(let i=0;i<32;i++){
 const w=commonWord(d,stop);
 console.log(JSON.stringify({k,i,states:d.t.length,w:w&&decoder(w)}));
 if(w===null){console.log(JSON.stringify({safe:true}));break;}
 try{
  const p=project(or(image(d,cap),singleton(seed)),k);
  const a=and(d,p);
  A(accept(a,seed));
  if(commonWord(minus(d,a),d)===null){
   const f=tape(...Object.values(decoder(w)));while(transition(f));
   console.log(JSON.stringify({fixpoint:true,clock:f.ticks}));
   break;
  }
  d=a;
 }catch(e){if(!/cap/.test(e.message))throw e;console.log(JSON.stringify({cap:e.message}));break;}
}
