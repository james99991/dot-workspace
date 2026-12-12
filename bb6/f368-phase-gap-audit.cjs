"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const P="101",a="01",K="011101",B=a.repeat(3);
let cases=0,moves=0;
for(let m=0;m<=32;m++)for(let g=0;g<=40;g++)
 for(const L of ["","1","101001","111011101011","001010001","0".repeat(80)+"1"]){
  const n=77+14*m+14*g;
  const z=tape("0","011"+L,P+B.repeat(m)+a+K+a.repeat(g)+K);
  for(let i=0;i<n;i++)A(transition(z));
  A.equal(z.q,3);
  A.deepEqual(sides(z),{L,R:P+K.repeat(m+2)+B+a.repeat(g),x:"1"});
  A(!transition(z));cases++;moves+=n;
 }
console.log({cases,moves});
