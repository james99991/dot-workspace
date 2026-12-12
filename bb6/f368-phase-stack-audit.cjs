"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const P="101",a="01",k="011101",M="011";
const tails=["","1","101001","111011101011","001010001","0".repeat(80)+"1"];
const strip=s=>s.replace(/0+$/,"");
let checks=0;
for(const L of tails)for(const R of tails){
 for(const [x,left,right,n,q,out] of [
  ["1",P+L,"0"+R,5,0,{x:"1",L,R:M+"0"+R}],
  ["1",a+P+L,"0"+R,5,3,{x:"1",L:a+L,R:P+"0"+R}],
  ["1",a+a+P+L,"0"+R,15,0,{x:"0",L:a+L,R:P+a+"0"+R}],
  ["0",L,"1"+M+R,4,0,{x:"1",L:a+a+L,R}],
 ]){
  const z=tape(x,left,right);
  for(let i=0;i<n;i++)A(transition(z));
  A.equal(z.q,q);
  A.deepEqual(sides(z),{x:out.x,L:strip(out.L),R:strip(out.R)});
  if(q===3)A(!transition(z));
  checks++;
 }
}
console.log({checks});
