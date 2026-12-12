"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const p="101",pair="01",k="011101";
const tails=["","1","01","001","101010","111000001","010010001"];
let cases=0,moves=0;
for(let m=0;m<18;m++)for(let t=0;t<18;t++)for(const L of tails){
  const w=tape("0","011"+L,p+pair.repeat(1+3*m)+k.repeat(2)+pair.repeat(3*t));
  const n=77+14*m+14*t;
  for(let i=0;i<n;i++)A(transition(w));
  const out=sides(w);
  A.equal(w.q,3);A.equal(out.x,"1");A.equal(out.L,L.replace(/0+$/,""));
  A.equal(out.R,p+k.repeat(m+2)+pair.repeat(3)+k.repeat(t));
  A(!transition(w));
  cases++;moves+=n;
}
console.log(JSON.stringify({cases,moves}));
