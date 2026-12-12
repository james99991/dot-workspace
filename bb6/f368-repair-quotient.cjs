"use strict";
const A=require("node:assert/strict");
const {ALPH,accept,encode,decoder,commonWord,minimize,specialize}=require("./f368-outer-preimage.cjs");
const {nfa,determinize,product,complement,image,widen,reverseDFA,singleton}=require("./f368-regular-quotient.cjs");
const {factory}=require("./f368-first-birth.cjs");
const {auditOne}=require("./f368-first-exit-audit.cjs");

const empty={t:[[0,0,0]],a:[false]};
const intersect=(a,b)=>minimize(product(a,b,(x,y)=>x&&y));
const union=(a,b)=>minimize(product(a,b,(x,y)=>x||y));
const diff=(a,b)=>minimize(product(a,b,(x,y)=>x&&!y));
const word=d=>commonWord(d,d);
const seed=encode("0","","101");
const rev=s=>[...s].reverse().join("");
const P="101",K="011101",I="01";

function goodRepairPattern(parity,cap,dom){
 const n=nfa(cap*4),s=n.id(),begin=n.id(),k=n.id(),end=n.id();
 n.edge(s,rev(I.repeat(parity?5:2)),begin);
 n.edge(begin,rev(I.repeat(6)),begin);
 n.edge(begin,rev(K),k); n.edge(k,rev(K),k);
 n.edge(k,P+"#01",end);
 n.a[end]=true;n.edge(end,"0",end);n.edge(end,"1",end);
 return intersect(determinize(n,[s],cap),dom);
}
function repairedFactory(cap){
 const f=factory(cap),even=goodRepairPattern(0,cap,f.dom),odd=goodRepairPattern(1,cap,f.dom);
 A.equal(commonWord(even,odd),null);
 const repair=union(even,odd);
 const alarm=diff(f.hazard,repair);
 const stop=minimize(specialize(empty,cap));
 return {...f,even,odd,repair,alarm,stop};
}
function transition(d,f,cap){
 const a=commonWord(d,f.alarm);
 if(a!==null)return {alarm:a};
 const normal=diff(d,f.repair);
 let post=image(normal,cap);
 let verify=commonWord(post,complement(f.dom));
 A.equal(verify,null,JSON.stringify({normalDirty:verify}));
 const rows=[];
 for(const [sub,steps] of [[intersect(d,f.even),2],[intersect(d,f.odd),3]]){
  if(word(sub)===null){rows.push([]);continue;}
  let x=sub,sizes=[x.t.length];
  for(let i=0;i<steps;i++){
   let bad=commonWord(x,f.stop);
   A.equal(bad,null,JSON.stringify({unexpectedStop:bad}));
   x=image(x,cap);
   sizes.push(x.t.length);
  }
  verify=commonWord(x,complement(f.dom));
  A.equal(verify,null,JSON.stringify({repairNotQualified:verify}));
  post=union(post,x);rows.push(sizes);
 }
 return {post,rows};
}
function audit(f,cap){
 let n=0,even=0,odd=0;
 for(let a=1;a<6;a++)for(let m=0;m<8;m++) for(const L of ["1","10101","10001","100101"]){
  const u={x:"0",L,R:P+K.repeat(a)+I.repeat(3*m+2)},w=encode(u.x,u.L,u.R);
  A(accept(f.dom,w));A(accept(f.hazard,w));A(accept(m%2?f.odd:f.even,w));
  const result=transition(singleton(w),f,cap);
  A(result.post);const b=word(result.post);
  A(b!==null);
  const c=decoder(b);A(!c.L.includes("11"));
  let v=u;
  for(let i=0;i<(m%2?3:2);i++){const z=auditOne(v,true);A(!z.p.hit);v=z.p;}
  A.equal(b,encode(v.x,v.L,v.R));
  if(m%2)odd++;else even++;n++;
 }
 return {n,even,odd};
}
function search(f,k,cap,depth,both){
 // Keeping the tag residuals prevents the approximate quotient from
 // conflating a repairable member with an unchecked alarm by construction.
 const tag=product(product(f.dom,f.even,a=>a),f.odd,a=>a);
 const right=both?reverseDFA(tag,cap):null;
 let d=singleton(seed),rows=[];
 for(let i=0;i<depth;i++){
  const t=transition(d,f,cap);
  if(t.alarm){
   const u=decoder(t.alarm),q=auditOne(u,true);
   return {i,k,both,rows,alarm:u,hit:q.p.hit,fresh:q.fresh,clock:q.p.clock};
  }
  const p=t.post,v=union(d,p);
  rows.push({pre:d.t.length,post:p.t.length,union:v.t.length,repair:t.rows});
  if(commonWord(p,complement(d))===null) return {i,k,both,rows,closed:true,dfa:d};
  d=widen(v,k,tag,cap);
  if(both)d=intersect(d,reverseDFA(widen(reverseDFA(v,cap),k,right,cap),cap));
  A.equal(commonWord(v,complement(d)),null);
  A.equal(commonWord(d,complement(f.dom)),null);
 }
 return {k,both,rows,closed:false};
}
if(require.main===module){
 const cap=Number(process.argv[2]??90000),depth=Number(process.argv[3]??18),f=repairedFactory(cap);
 console.log(JSON.stringify({dom:f.dom.t.length,repair:f.repair.t.length,alarm:f.alarm.t.length,audit:audit(f,cap)}));
 if(process.argv[4]!=="audit")for(const k of (process.argv[4]??"8,12,16,24,32").split(",").map(Number)){
  for(const both of [false,true]){
   try{console.log(JSON.stringify(search(f,k,cap,depth,both)));}
   catch(e){if(!/ cap$/.test(e.message))throw e;console.log(JSON.stringify({k,both,error:e.message}));}
  }
 }
}
module.exports={repairedFactory,transition,search};
