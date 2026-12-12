"use strict";
const A=require("node:assert/strict");
const {accept,encode,commonWord,minimize}=require("./f368-outer-preimage.cjs");
const {image,qualifiedTagged,product,complement}=require("./f368-regular-quotient.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const {fatalPattern}=require("./f368-fatal-family-search.cjs");
const {auditOne}=require("./f368-first-exit-audit.cjs");

const cap=90000;
const cert=require("./f368-fatal-family-certificate.json"),bad=cert.dfa;
A.equal(cert.states,49);A.equal(bad.t.length,cert.states);
A.equal(bad.a.length,bad.t.length);
A(bad.a.every(x=>typeof x==="boolean"));
for(const a of bad.t){A.equal(a.length,3);A(a.every(x=>Number.isSafeInteger(x)&&x>=0&&x<bad.t.length));}
const dom=qualifiedTagged(cap),target=fatalPattern(cap,dom,true);
const seed=encode("0","","101");
A(accept(dom,seed));A(!accept(bad,seed));
A.equal(commonWord(bad,complement(dom)),null);
A.equal(commonWord(target,complement(bad)),null);
const pred=exactPre(bad,dom,cap);
A.equal(commonWord(pred.dfa,complement(bad)),null,"backward closure fails");
const allowed=minimize(product(dom,bad,(a,b)=>a&&!b));
const imageOfAllowed=image(allowed,cap);
A.equal(commonWord(imageOfAllowed,bad),null,"forward closure fails");
A.equal(commonWord(imageOfAllowed,complement(dom)),null);
let sample=0,sampleSuccess=0,sampleStop=0,rawBlankCuts=0;
for(let n=0;n<6;n++)for(let m=0;m<8;m++){
 const w=encode("0","10101","101"+"011101".repeat(n)+"01".repeat(3*m+2)+"101");
 A(accept(target,w));A(accept(bad,w));
}
for(let r=1;r<4096;r++){
 const R=r.toString(2).replace(/0+$/,"");
 for(const x of ["0","1"])for(const L of ["","1","10101","000001","0101000101","1000101","111"]){
  const w=encode(x,L,R);if(!accept(allowed,w))continue;
  const ex=auditOne({x,L,R},true);
  sample++;
  if(!ex.p.hit){
   sampleSuccess++;A(accept(allowed,encode(ex.p.x,ex.p.L,ex.p.R)));
  }else{
   const c=tape(x,L,R);
   for(let j=0;j<ex.p.clock;j++)A(transition(c));
   A.equal(c.q,3);A.equal(sides(c).x,"1");A(!transition(c));sampleStop++;
  }
 }
}
// A bounded literal cross-check is independent of the model's
// all-words inclusion, not a proof of its equivalence.
let u={x:"0",L:"",R:"101"},clock=7;
while(clock<1273215){
 const w=encode(u.x,u.L,u.R);A(accept(allowed,w));
 const ex=auditOne(u,false);A(!ex.p.hit);
 if(clock+ex.p.clock>1273215)break;
 const next=auditOne(u,true);
 clock+=next.p.clock;rawBlankCuts++;u=next.p;
}
console.log(JSON.stringify({modelBackwardClosed:true,modelForwardClosed:true,states:bad.t.length,
  target:target.t.length,qualified:dom.t.length,allowed:allowed.t.length,forwardImage:imageOfAllowed.t.length,
  backwardNodes:pred.nodes,backwardLive:pred.live,sample,sampleSuccess,sampleStop,rawBlankCuts,
  blankTapeVerdict:false}));
