"use strict";
const A=require("node:assert/strict");
const {image,tagged,longTagged,qualifiedTagged,product,complement,singleton,directImage,widen,reverseDFA}=require("./f368-regular-quotient.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const {encode,decoder,accept,commonWord,minimize,specialize}=require("./f368-outer-preimage.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const richSeed=encode("0","","101011101");
const hasAdj={t:[[0,1,3],[0,2,3],[2,2,4],[3,3,3],[4,4,4]],a:[false,false,false,false,true]};
const and=(a,b)=>a&&b,diff=(a,b)=>a&&!b,or=(a,b)=>a||b;
const meet=(a,b)=>minimize(product(a,b,and)),join=(a,b)=>minimize(product(a,b,or));
const difference=(a,b)=>minimize(product(a,b,diff));
const empty={t:[[0,0,0]],a:[false]};
function model(cap){
 const all=process.env.F368_QUALIFIED==="1"?qualifiedTagged(cap):process.env.F368_LONG_FLAT==="1"?longTagged(cap):tagged(cap),rich=meet(all,hasAdj),flat=difference(all,hasAdj);
 const bad1=minimize(specialize(empty,cap));
 const bad2=exactPre(meet(flat,bad1),rich,cap).dfa;
 const hazard=join(meet(rich,bad1),bad2);
 function post(d){
  const first=image(d,cap);
  A.equal(commonWord(first,complement(all)),null);
  const mid=meet(first,flat),last=image(mid,cap);
  A.equal(commonWord(last,complement(rich)),null,"two flat outputs are impossible");
  return join(meet(first,rich),last);
 }
 function pre(d){
  const a=exactPre(d,rich,cap).dfa;
  const mid=exactPre(d,flat,cap).dfa;
  const b=exactPre(mid,rich,cap).dfa;
  return join(a,b);
 }
 function advance(w){
  A(accept(rich,w));
  let u=decoder(w),clock=0;
  const c=tape(u.x,u.L,u.R);
  const via=[];
  for(let n=0;n<2;n++){
   const h=episode(u.x,u.L,u.R);
   for(let j=0;j<h.clock;j++)A(transition(c));
   clock+=h.clock;
   if(h.hit){
    A(c.q===3&&c.ones.has(c.head)&&!transition(c));
    return {hit:true,clock,via};
   }
   const v={x:h.x,L:h.L,R:h.R};
   A.deepEqual(sides(c),v);
   const code=encode(v.x,v.L,v.R);
   A.equal(directImage(encode(u.x,u.L,u.R)),code);
   A(accept(all,code));
   if(accept(rich,code))return {hit:false,clock,via,word:code};
   const cut=u.L.length-v.L.length;
   A(cut>0&&u.L.endsWith(v.L)&&u.L[cut-1]==="1");
   via.push(code);u=v;
  }
  throw Error("two flat outputs");
 }
 return {rich,hazard,post,pre,advance};
}
function search(m,k,cap,rounds,both,dir,guardHalt){
 const rg=both?reverseDFA(m.rich,cap):null;
 const p=guardHalt?product(m.rich,m.hazard,diff):m.rich;
 const rp=both&&(guardHalt?product(rg,reverseDFA(m.hazard,cap),diff):rg);
 let d=dir==="post"?singleton(richSeed):m.hazard;
 const stats=[],history=[],unions=[];
 for(let i=0;i<rounds;i++){
  history.push(d);
  const w=dir==="post"?commonWord(d,m.hazard):accept(d,richSeed)?richSeed:null;
  if(w!==null){
   if(dir==="pre"){
    let n=0,v=richSeed;
    while(n<=i){
     const x=m.advance(v);
     A(!x.hit,"authentic blank-rooted halt in bounded exact validation");
     n++;v=x.word;
    }
    return {dir,k,both,guardHalt,i,stats,seedInAbstractBad:true,exactRichTest:n};
   }
   const x=m.advance(w);
   A(x.hit);
   const lineage=[];let z=w;
   for(let j=i;j>0;j--){
    if(!accept(unions[j-1],z)){lineage.push({inventedAt:j,word:z,...decoder(z)});break;}
    if(accept(history[j-1],z))continue;
    const a=commonWord(history[j-1],m.pre(singleton(z)));
    A(a!==null);A.equal(m.advance(a).word,z);
    lineage.push({step:j,from:a,to:z});z=a;
   }
   return {dir,k,both,guardHalt,i,stats,prepared:{...decoder(w),clock:x.clock,via:x.via},lineage};
  }
  let stage="image";
  try{
   const next=dir==="post"?m.post(d):m.pre(d),u=join(d,next);
   stats.push([d.t.length,next.t.length,u.t.length]);
   if(commonWord(next,complement(d))===null)return {dir,k,both,guardHalt,i,stats,closed:true,dfa:d};
   unions.push(u);stage="widen";
   d=widen(u,k,p,cap);
   if(both){
    const v=reverseDFA(widen(reverseDFA(u,cap),k,rp,cap),cap);
    d=meet(d,v);
   }
   A.equal(commonWord(u,complement(d)),null);
   A.equal(commonWord(d,complement(m.rich)),null);
  }catch(e){if(!/ cap$/.test(e.message))throw e;return {dir,k,both,guardHalt,i,stats,stage,error:e.message};}
 }
 return {dir,k,both,guardHalt,stats,limit:rounds};
}
function audit(m){
 const seed=tape("0","","");
 for(let i=0;i<28;i++)A(transition(seed));
 A.deepEqual(sides(seed),decoder(richSeed));A.equal(seed.q,0);
 let w=richSeed;
 for(let i=0;i<12;i++){
  const h=m.advance(w);A(!h.hit);
  const q=m.post(singleton(w));
  A(accept(q,h.word));A.equal(commonWord(q,complement(singleton(h.word))),null);
  A(accept(m.pre(singleton(h.word)),w));
  w=h.word;
 }
}
if(require.main===module){
 const cap=Number(process.argv[4]??60000),rounds=Number(process.argv[5]??35);
 const m=model(cap);audit(m);
 for(const dir of (process.argv[3]??"post").split(","))
  for(const k of (process.argv[2]??"6,8,12,16,24").split(",").map(Number))
   for(const both of (process.env.F368_BOTH==="1"?[true]:[false])){
    const g=process.env.F368_KEEP_HAZARD==="1";
    console.log(JSON.stringify(search(m,k,cap,rounds,both,dir,g)));
   }
}
module.exports={model,audit};
