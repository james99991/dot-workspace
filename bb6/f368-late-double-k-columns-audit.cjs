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
for(const f of (process.argv[2]==="framed"?refinements.slice(0,2):refinements))dom=minus(dom,padded(require("./f368-"+f+".json")));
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

if(process.argv[2]!=="framed") dom=minus(dom,padded(require('./f368-all-stop-right16-guard.json')));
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
const useRight=process.argv[2]==='right';
if(useRight)dom=minus(dom,padded(require('./f368-right-marginal-guard.json')));
const P=['101',false],A1=['01',true],K1=['011101',false];

const holes=or(side('0','01101'),side('0','011001')), k2=pattern([P,A1,K1,K1]);
const fatal=and(holes,pattern([P,['01',false],['010101',true],K1,K1]));
for(const f of ["left-shards-guard","left-shards-packet-guard","right-marginal-guard","late-double-k-framed-guard"])
 dom=minus(dom,padded(require("./f368-"+f+".json")));
for(const t of [0,1,2,3,4,5,6]){
 const T=and(and(and(dom,stop),holes),pattern([P,["01",false],["010101",true],K1,K1,["01".repeat(3*t),false]]));
 let at=T,seen=T;const sizes=[];
 try{
  for(let i=0;i<10;i++){
   const p=exactPre(at,dom,cap).dfa,f=minus(p,seen),u=commonWord(f,dom);
   if(u===null){
     A(!accept(seen,seed));A.equal(commonWord(image(minus(dom,padded(seen)),cap),padded(seen)),null);
     A.equal(commonWord(exactPre(seen,dom,cap).dfa,complement(padded(seen))),null);
     console.log({t,closed:true,sizes,guard:seen.t.length});break;
   }
   sizes.push(f.t.length);A(!accept(f,seed));seen=or(seen,f);at=f;
   if(i===9)console.log({t,closed:false,sizes});
  }
 }catch(e){if(!/cap/.test(e.message))throw e;console.log({t,error:e.message,sizes});}
}
