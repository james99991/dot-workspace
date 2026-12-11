"use strict";
const A=require("node:assert/strict");
const {episode}=require("./f368-wide-gate.cjs");
const {next}=require("./f368-thin-gate.cjs");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {tagAllowed,qualifiedTagged}=require("./f368-regular-quotient.cjs");
const {right9,accept,encode}=require("./f368-outer-preimage.cjs");
const at=(s,i)=>s[i]??"0",trim=s=>s.replace(/0+$/,"");
const adjacent=(s,i)=>at(s,i)==="1"&&at(s,i+1)==="1";
function auditOne(u,checkRaw){
 const p=episode(u.x,u.L,u.R);
 let x=u.x,B=[],i=0;
 while(at(u.R,i)==="1"){
  B.push("0"+(x==="0"?"1":"0"));x=at(u.R,i+1);i+=2;
 }
 const bank=B.reverse().join(""),ll=bank+u.L;
 let st="QP:",cut=0;
 while(st!=="hit"&&st!=="escape"){
  A(cut<ll.length+9);st=next(st,at(ll,cut++));
 }
 A.equal(st==="hit",p.hit);
 if(p.hit)return {p};
 const pad=+(p.x==="1"&&at(p.R,3)==="1");
 A.equal(trim("0".repeat(pad)+ll.slice(cut)),p.L);
 const inherited=[],fresh=[];
 for(let j=0;j+1<p.L.length;j++){
  if(!adjacent(p.L,j))continue;
  const i=cut+j-pad-bank.length;
  A(j>=pad);
  if(i>=0){A(adjacent(u.L,i));inherited.push([i,j]);}
  else {A.equal(i,-1);A(u.x==="0"&&u.L[0]==="1");A(j>=4);fresh.push(j);}
 }
 if(checkRaw){
  const c=tape(u.x,u.L,u.R);
  for(let i=0;i<p.clock;i++)A(transition(c));
  A(c.q===0);
  A.deepEqual(sides(c),{x:p.x,L:p.L,R:p.R});
 }
 return {p,inherited,fresh,cut,pad,pairs:B.length};
}
if(require.main===module){
 let n=0,returns=0,fresh=0,closest=Infinity,surface=0,witness=null,nearWitness=null;
 const rem=(x,m)=>((x>>>0)%m);
 let rand=0x137a19c3;
 function sample(){rand^=rand<<13;rand^=rand>>>17;rand^=rand<<5;return rand>>>0;}
 const tagged=qualifiedTagged(50000);
 const record=u=>{
  if(!right9(u.R)||!tagAllowed(u)||!accept(tagged,encode(u.x,u.L,u.R)))return;
  n++;
  const q=auditOne(u,true);
  if(q.p.hit)return;
  returns++;
  for(const j of q.fresh){
   fresh++;
   if(j<closest){closest=j;witness={u,cut:q.cut,output:q.p.L,first:j};}
  }
  for(const [i,j] of q.inherited)if(i>=4&&j<4){
   surface++;
   nearWitness??={u,cut:q.cut,pairs:q.pairs,output:q.p.L,i,j};
  }
 };
 for(let i=1;i<16384;i++){
  const R=i.toString(2).replace(/0+$/,"");
  if(!right9(R))continue;
  for(let j=0;j<20;j++){
   const L=trim(sample().toString(2).padStart(32,"0").slice(0,1+sample()%16));
   record({x:String(sample()%2),L,R});
  }
 }
 for(const L of ["1","0011","1000111","000000011"])record({x:"0",L,R:"1010111010101"});
 A(fresh>0);
 const v={x:"0",L:"0101111",R:"10101101"},first=auditOne(v,true),raw=tape(v.x,v.L,v.R);
 A.deepEqual(first.inherited,[[5,0]]);A.equal(first.p.clock,29);
 for(let i=0;i<68;i++)A(transition(raw));
 A(raw.q===3&&raw.ones.has(raw.head)&&!transition(raw));
 console.log(JSON.stringify({checked:n,returns,fresh,closest,surface,witness,nearWitness,preparedSurfaceStop:68}));
 // Same prefix covered by the earlier raw replay, now with actual
 // occurrence IDs. No larger stopping-time claim is made.
 let u={x:"0",L:"",R:"101"},clock=7,index=0,born=0,erased=0;
 let min=Infinity,latest=0,nearCount=0,maxAge=0,ids=new Map(),sampleBirth;
 while(clock<1273215){
  const q=auditOne(u,false);
  A(!q.p.hit);if(clock+q.p.clock>1273215)break;clock+=q.p.clock;index++;
  const nextIds=new Map();
  for(const [old,j] of q.inherited){
   A(ids.has(old));const id=ids.get(old);nextIds.set(j,id);
   maxAge=Math.max(maxAge,index-id.since);
   if(j<4)nearCount++;
  }
  erased+=ids.size-q.inherited.length;
  for(const j of q.fresh){
   born++;nextIds.set(j,{since:index});min=Math.min(min,j);latest=index;
   sampleBirth??={at:index,clock,j};
  }
  ids=nextIds;u=q.p;
 }
 console.log(JSON.stringify({alreadyKnownBlankPrefix:{fusedCuts:index,clock,born,erased,stillPresent:ids.size,minBirth:Number.isFinite(min)?min:null,latest,maxAge,nearCount,sampleBirth}}));
}
module.exports={auditOne};
