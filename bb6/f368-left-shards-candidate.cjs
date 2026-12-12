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
let short=close(and(hitSmall,side('1')));
for(const p of [s1,s2])short=or(short,close(and(and(hit,hard),p)));
for(let n=0;n<=6;n++)for(let i=0;i<2**Math.max(0,n-1);i++){
 const L=n===0?'':(n===1?'1':i.toString(2).padStart(n-1,'0')+'1');
 if(L==='01101'||L==='011001')continue;
 short=or(short,close(and(hit,side('0',L))));
}
let candidate=short,target=shortTarget;
if(process.argv[2]==='width'){
 const regions=[box(24,9),box(26,8),box(29,6),and(side('1'),box(22,-1))];
 candidate={t:[[0,0,0]],a:[false]};
 for(const p of regions)candidate=or(candidate,close(and(hit,p)));
 target=and(hit,regions.reduce(or));
}
if(process.argv[2]==="packet"){
 const shortAudit=audit(short,shortTarget);
 A.equal(shortAudit.bad,433);
 dom=minus(dom,padded(short));
 const digit=k=>["01".repeat(k),false], star=k=>["01".repeat(k),true];
 const regions=[
  pattern([P,A1,K1,K1,K1,A1]),
  pattern([P,star(3),K1,K1,digit(1),star(3)]),
  pattern([P,digit(4),star(3),K1,K1]),
 ];
 const relevant=p=>and(and(and(dom,stop),hard),p);
 const all=regions.map(relevant);
 candidate=all.map(close).reduce(or);
 target=all.reduce(or);
}
const w="101011010101010101010101010101";
const c=tape("0","01101",w);
while(transition(c));
A.equal(c.ticks,19);
A.equal(c.q,3);
A.equal(sides(c).x,"1");
if(process.argv[2]!=="width") A(accept(minus(dom,padded(candidate)),[...w].reverse().join("")+"#001101"));
console.error(JSON.stringify(audit(candidate,target)));
if(process.argv[3]==='json')console.log(JSON.stringify(candidate));

