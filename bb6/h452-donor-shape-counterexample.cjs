"use strict";
// These start on prepared E tapes, not a blank tape. Reproduce
// two limits of the D2 return-shape conjecture without any skip.
const A=require("node:assert/strict"),{step,start:macroSeed}=require("./h452-frontier-big.cjs");
const W=x=>["W",BigInt(x)],O=x=>["O",BigInt(x)],Z=x=>["Z",BigInt(x)];
const machine="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const cfg=(a,N)=>({q:4,l:[O(3),W(a[0]),...a.slice(1).flatMap(w=>[Z(2),W(w)]),O(2)],
 r:[W(2),O(2),W(N),O(2),W(10)]});
function giveTape(s){
 const bits=a=>a.map(([t,n])=>({O:"1",Z:"0",W:"011"})[t].repeat(Number(n))).join("");
 const T=new Set(),offset=+(s.q<=1);
 [...bits(s.l)].forEach((v,i)=>{if(v==="1")T.add(-i-offset)});
 [...bits(s.r)].forEach((v,i)=>{if(v==="1")T.add(i+1-offset)});
 return T;
}
function physical({t,h}){
 return [...t].map(x=>x-h).sort((a,b)=>a-b);
}
function advance(p){
 const op=machine[2*p.q+Number(p.t.has(p.h))];
 if(op==="---")return false;
 if(op[0]==="1")p.t.add(p.h);else p.t.delete(p.h);
 p.h+=op[1]==="R"?1:-1;p.q=op[2].charCodeAt(0)-65;p.steps++;
 return true;
}
function check(start,n,initialSteps=0){
 const p={q:start.q,t:giveTape(start),h:0,steps:initialSteps};
 let s=start;
 for(let j=0;j<n;j++){
  const out=step(s);A(out,"unexpected absent macro edge");
  for(let k=0n;k<out.k;k++)A(advance(p),"literal halted early");
  A.equal(p.q,out.q);
  A.deepEqual(physical(p),physical({t:giveTape(out),h:0}));
  s=out;
 }
 return {s,p};
}
const {s,p}=check(cfg([25,8,2,2],1024),14524);
A.equal(step(s),null);
A.equal(p.q,5);A.equal(p.t.has(p.h),false);
A.equal(advance(p),false);
const {s:r,p:q}=check(cfg([3,4,2],256),11146);
const want=cfg([81,214,2],384);
A.deepEqual({q:r.q,l:r.l,r:r.r},want);
A.equal(p.steps,3114086);A.equal(q.steps,1228605);
const blank={q:0,t:new Set(),h:0,steps:0};
A(advance(blank));
const seed=macroSeed();
A.equal(blank.q,seed.q);
A.deepEqual(physical(blank),physical({t:giveTape(seed),h:0}));
const {s:root,p:live}=check(seed,3357,blank.steps);
A.deepEqual({q:root.q,l:root.l,r:root.r},cfg([53,2],64));
A.equal(live.steps,66921);
console.log(JSON.stringify({blankToDonor:{widths:[53,2],N:64,macroSteps:3357,literalSteps:live.steps},
 preparedHalt:{widths:[25,8,2,2],N:1024,macroSteps:14524,literalSteps:p.steps},
 preparedUnlockedReturn:{widths:[3,4,2],N:256,macroSteps:11146,outWidths:[81,214,2],outN:384,literalSteps:q.steps}}));
