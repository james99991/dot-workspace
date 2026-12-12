"use strict";
const A=require("node:assert/strict");
const { graph }=require("./f368-fatal-product-graph.cjs");
const { accept }=require("./f368-outer-preimage.cjs");
const { tape,sides }=require("./f368-two-sweep.cjs");
const { transition }=require("./f368-replay.cjs");
const { allow }=graph();
const guards=['extended-fatal-guard','framed-connector-guard','separator-j6-candidate',
  'left101-canonical','middle-fatal-guard','seam-fatal-guard']
  .map(k=>require('./f368-'+k+'.json'));
const enc=(L,R)=>[...R].reverse().join('')+'#0'+L;
const safe=(L,R)=>{const w=enc(L,R);return accept(allow,w)&&guards.every(d=>!accept(d,w));};
function replay(L,R,n){
  const z=tape('0',L,R);
  for(let i=0;i<n;i++) A(transition(z));
  A.equal(z.q,3); A.equal(sides(z).x,'1'); A(!transition(z));
}
const P='101',K='011101',a='01',r0=P+K+a.repeat(2)+P+a.repeat(7);
const mid='10101110101011'+a.repeat(2)+P+a.repeat(7);
A(safe('',P)); A(!safe('101',r0)); A(!safe('10101',r0)); A(!safe('',mid));
replay('101',r0,209);replay('10101',r0,209);replay('',mid,236);
const r1=P+K+a.repeat(5)+P+a.repeat(7);
console.log(JSON.stringify({excluded209:[['101',r0],['10101',r0]],excluded236:['',mid],
  nextBand:{left:'10101',right:r1,accepted:safe('10101',r1)}}));
replay('10101',r1,239);
