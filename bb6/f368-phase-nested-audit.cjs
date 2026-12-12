"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const P="101",a="01",K="011101",M="011",l=P+a+P,r=P+M;
const strip=s=>s.replace(/0+$/,"");
const tails=["","1","101001","111011101011","001010001","0".repeat(80)+"1"];
let checks=0;
for(const L of tails)for(const R of tails){
 const z=tape("0",l+L,r+"0"+R);
 for(let i=0;i<24;i++)A(transition(z));
 A.equal(z.q,3);A.deepEqual(sides(z),{x:"1",L:strip(a+L),R:strip(r+K+"0"+R)});A(!transition(z));checks++;
}
for(const [w,n,j] of [
 ["KAAKAAKAAKKAA",444,6],["KAAKAAKKAKAAA",484,6],["KAAKAAKKAKAKA",700,7]
]){
 for(const L of tails){
  const z=tape("0",L,P+w.replaceAll("A",a).replaceAll("K",K));
  for(let i=0;i<n-24;i++){A(z.head>=0);A(transition(z));}
  A.equal(z.q,0);A.deepEqual(sides(z),{x:"0",L:l+a+L,R:r+K.repeat(j)});
  for(let i=0;i<24;i++){A(z.head>=0);A(transition(z));}
  A.equal(z.q,3);A.deepEqual(sides(z),{x:"1",L:a+a+L,R:r+K.repeat(j+1)});A(!transition(z));checks++;
 }
}
console.log({checks});
