"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {nfa,determinize,product,complement,image}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord,accept,decoder,specialize}=require("./f368-outer-preimage.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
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
const refinements=["extended-fatal-guard","framed-connector-guard"];
for(const f of refinements)dom=minus(dom,padded(require("./f368-"+f+".json")));
function side(x,L=null,prefix=false){
 const a=nfa(cap),s=a.id(),e=a.id();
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
const P=['101',false],K1=['011101',false];
const holes=or(side('0','01101'),side('0','011001'));
for(const f of ["late-double-k-framed-guard"])
 dom=minus(dom,padded(require("./f368-"+f+".json")));
const {widen,reverseDFA,directImage}=require("./f368-regular-quotient.cjs");
const target=and(and(and(dom,stop),holes),pattern([P,["01",false],["010101",true],K1,K1,["010101",true]]));
const reverseDom=reverseDFA(dom,cap);
let protectedDfa={t:[[0,0,0]],a:[false]};
const {singleton}=require("./f368-regular-quotient.cjs");
let actual=seed;
for(let n=0;n<30;n++){A(actual);protectedDfa=or(protectedDfa,singleton(actual));actual=directImage(actual);}
for(const k of (process.argv[2]||"3").split(",").map(Number)){
 let all=target;
 for(let i=0;i<20;i++)try{
   const p=exactPre(all,dom,cap).dfa,u=or(all,p);
   if(commonWord(p,complement(padded(all)))===null){
     A(!accept(all,seed));
     const safe=minus(dom,padded(all));
     A.equal(commonWord(target,safe),null);
     A.equal(commonWord(image(safe,cap),padded(all)),null);
     A.equal(commonWord(exactPre(all,dom,cap).dfa,complement(padded(all))),null);
     console.log(JSON.stringify(all));
     console.error({k,i,closed:true,all:all.t.length});break;
   }
   const real=commonWord(u,protectedDfa);
   if(real!==null){console.error({k,i,protectedConflict:decoder(real)});break;}
   let v=widen(u,k,dom,cap);
   v=and(v,reverseDFA(widen(reverseDFA(u,cap),k,reverseDom,cap),cap));
   all=minus(v,protectedDfa); A.equal(commonWord(u,complement(all)),null);
   console.error({k,i,newSize:all.t.length,exact:u.t.length});
 }catch(e){if(!/cap/.test(e.message))throw e;console.error({k,i,error:e.message});break;}
}
