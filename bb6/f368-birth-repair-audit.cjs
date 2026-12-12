"use strict";
const A=require("node:assert/strict");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const {auditOne}=require("./f368-first-exit-audit.cjs");
const P="101",K="011101",I="01",G="010001",J=K+I.repeat(3);
const run=(n,k)=>P+K.repeat(n)+I.repeat(k);
const trim=s=>s.replace(/0+$/,"");
const oldTails=[];
for(let i=1;i<128;i++){
 const L=trim(i.toString(2));
 if(!L.includes("11")&&!oldTails.includes(L))oldTails.push(L);
}
function advance(c,n){for(let i=0;i<n;i++) A(transition(c));}
function actualReturn(u){
 const q=auditOne(u,true);
 A(!q.p.hit);
 return q;
}
let checked=0,oddRepairs=0,evenRepairs=0,zeroGroupHalts=0,opaqueFirst=0,finalPHalts=0;
for(let n=1;n<=8;n++)for(let m=0;m<10;m++) for(const L of oldTails){
 const u={x:"0",L,R:run(n,3*m+2)},b=actualReturn(u);
 const W="1"+G.repeat(n-1)+I.repeat(2);
 A.equal(b.p.clock,6*n+14*m+23);
 A.deepEqual([b.p.x,b.p.L,b.p.R],["0",W+L,P+K.repeat(m+1)]);
 A.deepEqual(b.fresh,[6*n-2]); A.equal(b.cut,6*m+9);
 const r=actualReturn(b.p);
 if(m%2===0){
  const k=m/2;
  const raw=tape(b.p.x,b.p.L,b.p.R);
  const localClock=56*k+10*(n-1)+61;
  advance(raw,localClock);
  A.equal(raw.q,3);
  A.deepEqual(sides(raw),{x:"0",L,R:K.repeat(n)+P+I.repeat(3)+J.repeat(k)});
  A(localClock<r.p.clock);
  A(!r.p.L.includes("11"));oddRepairs++;
 }else{
  const k=(m-1)/2;
  A.equal(r.p.clock,56*k+77);
  A.deepEqual([r.p.x,r.p.L,r.p.R],["0",W.slice(1)+L,P+I+J.repeat(k+1)]);
  A.deepEqual(r.inherited,[[6*n-2,6*n-3]]);
  const s=actualReturn(r.p);
  A(!s.p.L.includes("11"));evenRepairs++;
 }
 checked++;
}
// The input to the genuine halt family has no QP group.
for(let m=0;m<16;m++)for(const L of ["1","10101","101101","11111"]){
 const c=tape("0",L,run(0,3*m+2));
 advance(c,14*m+23);
 A.equal(c.q,3);A.equal(sides(c).x,"1");A(!transition(c));zeroGroupHalts++;
}
// The first transfer leaves a separately spaced right suffix untouched.
for(let n=1;n<5;n++)for(let m=0;m<8;m++)for(const T of ["1","001","1011011"]){
 const u={x:"0",L:"10011",R:run(n,3*m+2)+"00"+T},c=tape(u.x,u.L,u.R);
 advance(c,6*n+14*m+23);
 A.equal(c.q,0);
 A.deepEqual(sides(c),{x:"0",L:"1"+G.repeat(n-1)+I.repeat(2)+u.L,R:P+K.repeat(m+1)+"0"+T});
 opaqueFirst++;
}
// A single P after the alternating group changes the result
// although the first born left side is identical. Check the two
// clock formulas on the literal transition table.
for(let n=0;n<9;n++)for(let m=0;m<10;m++)for(const L of oldTails){
 const u={x:"0",L,R:run(n,3*m+2)+P},c=tape(u.x,u.L,u.R);
 advance(c,n?30*n+30*m+39:14*m+21);
 A.equal(c.q,3);A.equal(sides(c).x,"1");A(!transition(c));finalPHalts++;
}
const prior=["1010111010101","1010111010101","1010111010111010101","1010111010111010111010111010101"];
for(const R of prior){
 const rs=actualReturn({x:"0",L:"10101",R});
 A.equal(rs.fresh.length,1);
 const second=actualReturn(rs.p);
 if(second.p.L.includes("11"))A(!actualReturn(second.p).p.L.includes("11"));
}
console.log(JSON.stringify({checked,oddRepairs,evenRepairs,zeroGroupHalts,opaqueFirst,finalPHalts,
  coveredPriorFalseAlarms:prior.length,blankReachabilityEstablished:false}));
