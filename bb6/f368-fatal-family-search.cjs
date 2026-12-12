"use strict";
const A=require("node:assert/strict");
const {ALPH,accept,encode,decoder,commonWord,minimize}=require("./f368-outer-preimage.cjs");
const {nfa,determinize,product,complement,qualifiedTagged}=require("./f368-regular-quotient.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const {repairedFactory}=require("./f368-repair-quotient.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");

const P="101",K="011101",I="01", rev=s=>[...s].reverse().join("");
const seed=encode("0","","101"),empty={t:[[0,0,0]],a:[false]};
const intersect=(a,b)=>minimize(product(a,b,(x,y)=>x&&y));
const union=(a,b)=>minimize(product(a,b,(x,y)=>x||y));
const diff=(a,b)=>minimize(product(a,b,(x,y)=>x&&!y));
function fatalPattern(cap,dom,withZero=false){
 const a=nfa(cap*4),s=a.id(),i=a.id(),k=a.id(),e=a.id();
 a.edge(s,P+rev(I.repeat(2)),i);
 a.edge(i,rev(I.repeat(3)),i);
 a.edge(i,rev(K),k);a.edge(k,rev(K),k);
 a.edge(k,P+"#01",e);
 if(withZero)a.edge(i,P+"#01",e);
 a.a[e]=true;a.edge(e,"0",e);a.edge(e,"1",e);
 return intersect(determinize(a,[s],cap),dom);
}
function audit(fatal){
 let n=0;
 for(let a=1;a<6;a++)for(let m=0;m<8;m++) for(const L of ["1","10101","10001","100101"]){
  const u={x:"0",L,R:P+K.repeat(a)+I.repeat(3*m+2)+P},w=encode(u.x,u.L,u.R);
  A(accept(fatal,w));
  const raw=tape(u.x,u.L,u.R);const time=30*a+30*m+39;
  for(let j=0;j<time;j++)A(transition(raw));
  A.equal(raw.q,3);A.equal(sides(raw).x,"1");A(!transition(raw));
  n++;
 }
 return n;
}
function backward(cap,depth,macro,dirty){
 const f=repairedFactory(cap),qualified=qualifiedTagged(cap),dom=dirty?qualified:f.dom;
 let d=fatalPattern(cap,dom),seen=empty;
 console.log(JSON.stringify({macro,dirty,domain:dom.t.length,target:d.t.length,audit:audit(d)}));
 for(let k=0;k<depth;k++){
  const w=commonWord(d,complement(seen));
  if(w===null){console.log(JSON.stringify({k,closed:true,states:seen.t.length}));return;}
  if(accept(d,seed)){console.log(JSON.stringify({k,seedCandidate:true}));return;}
  const row={k,states:d.t.length,fresh:decoder(w)};
  seen=union(d,seen);
  try{
   const u=exactPre(d,dom,cap);
   row.raw=[u.nodes,u.live];
   let p=u.dfa;
   if(macro){
    p=diff(p,f.repair);
    const step1=exactPre(d,qualified,cap).dfa;
    const step2=exactPre(step1,qualified,cap).dfa;
    const step3=exactPre(step2,qualified,cap).dfa;
    const b=intersect(step2,f.even),c=intersect(step3,f.odd);
    row.repairs=[b.t.length,c.t.length];
    p=union(union(p,b),c);
   }
   d=p;
   console.log(JSON.stringify(row));
  }catch(e){if(!/ cap$/.test(e.message))throw e;console.log(JSON.stringify({...row,error:e.message}));return;}
 }
}
if(require.main===module)backward(Number(process.argv[2]??100000),Number(process.argv[3]??6),
 process.argv[4]==="macro",process.argv[4]==="dirty");
module.exports={fatalPattern,audit,backward};
