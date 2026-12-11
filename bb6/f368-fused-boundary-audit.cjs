"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const {tagAllowed}=require("./f368-regular-quotient.cjs");
const {model}=require("./f368-rich-quotient.cjs");
const {run,encode,decoder,right9}=require("./f368-outer-preimage.cjs");
const tails=["","1","1010011","1001000010101101"];
let variants=0,maxClock=0;
for(let n=1;n<=128;n++)for(const tail of tails){
 const L=(n%2?"11":"1")+tail,R="101110".repeat(n)+"1";
 A(right9(R)); A(!tagAllowed({x:"0",L,R}));
 const clock=n%2?56*((n-1)/2)+42:56*(n/2)+9;
 const c=tape("0",L,R);
 for(let i=0;i<clock;i++)A(transition(c));
 A(c.q===3&&c.ones.has(c.head)&&!transition(c));
 variants++;maxClock=Math.max(maxClock,clock);
}
const seed=tape("0","","");
for(let i=0;i<7;i++)A(transition(seed));
A.deepEqual(sides(seed),{x:"0",L:"",R:"101"});
let inputs=0,halt=0,returnCount=0,cases=[0,0,0,0];
let throughFlat=0,flatThenStop=0,flatThenRich=0,maxFlatDrop=0;
const rich=model(50000);
for(let r=1;r<256;r++){
 const R=r.toString(2).replace(/0+$/,"");
 if(!right9(R)||R.startsWith("10110"))continue;
 for(let l=0;l<64;l++)for(const x of ["0","1"]){
  const L=l?l.toString(2).replace(/0+$/,""):"";
  const c=tape(x,L,R),p=episode(x,L,R),out=run(encode(x,L,R));
  for(let i=0;i<p.clock;i++)A(transition(c));
  inputs++;
  if(p.hit){
   A(c.q===3&&c.ones.has(c.head)&&!transition(c));A.equal(out,null);halt++;
  }else{
   const z=sides(c);A.equal(c.q,0);A(right9(z.R));A(tagAllowed(z));
   A(!z.R.startsWith("10110"));
   A.deepEqual(z,{x:p.x,L:p.L,R:p.R});A.deepEqual(z,decoder(out));
   const tag=z.R.startsWith("101011101")?0:z.R.startsWith("101011011")?1:z.R.startsWith("10101")?2:3;
   cases[tag]++;returnCount++;
   if(!z.R.includes("11")){
    const drop=L.length-z.L.length;
    A(drop>0&&L.endsWith(z.L)&&L[drop-1]==="1");
    A.equal(z.x,"0");A.equal(z.R[4],"1");
    const q=episode(z.x,z.L,z.R);
    for(let i=0;i<q.clock;i++)A(transition(c));
    if(q.hit){
     A(c.q===3&&c.ones.has(c.head)&&!transition(c));flatThenStop++;
    }else{
     A(c.q===0&&q.R.includes("11"));
     A.deepEqual(sides(c),{x:q.x,L:q.L,R:q.R});flatThenRich++;
    }
    if(R.includes("11")&&tagAllowed({x,L,R})){
     const t=rich.advance(encode(x,L,R));
     A.equal(t.hit,q.hit);A.equal(t.clock,p.clock+q.clock);
     A.equal(t.via.length,1);
     if(!q.hit)A.deepEqual(decoder(t.word),{x:q.x,L:q.L,R:q.R});
    }
    throughFlat++;maxFlatDrop=Math.max(maxFlatDrop,drop);
   }
  }
 }
}
A(cases.every(n=>n>0));
console.log(JSON.stringify({ray:{variants,maxClock},macro:{inputs,halt,returnCount,cases,throughFlat,flatThenStop,flatThenRich,maxFlatDrop},seed:"7 literal steps: A0, empty left, right 101"}));
