"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides,sweep}=require("./f368-two-sweep.cjs");
const {next}=require("./f368-thin-gate.cjs");
const observe=(s,d)=>[...d].reduce((q,b)=>next(next(q,"0"),b),s);
const P="101",Q="011",K=Q+P,TSTART="10110";
const trim=w=>w.replace(/0+$/,""),at=(s,i)=>s[i]??"0";
const pairs=w=>[...w].map(b=>"0"+b).join("");
function walk(c,n){for(let j=0;j<n;j++)A(transition(c));return c;}
function boundary(c,q,x,L,R){
 A.equal(c.q,q); A.deepEqual(sides(c),{x,L:trim(L),R:trim(R)});
}
function boot(x,R){
 let i=0,d=[];
 while(at(R,i)==="1"){
  d.push(x==="1"?"0":"1");
  x=at(R,i+1);i+=2;
 }
 return {d:d.reverse().join(""),S:R.slice(i),clock:i+(x==="1"?2:4)};
}
function reduce(d,S) {
 let clock=0,mixed=0,max=-1,tri=0;
 let h=tag(P+S);
 while(d.length>=3){
  if(d.startsWith("11")){
   S=K+S;h=observe(h,"101");clock+=d[2]==="1"?8:10;d=d.slice(3);tri++;continue;
  }
  if(d.startsWith("101")){
   let a=0;
   while(d[3+a]==="1")a++;
   if(3+a===d.length){
    return {S:"1011"+"01".repeat(a+1)+S,rem:"",kind:"thin",clock:clock+6+12*a,mixed,max,tri};
   }
   if(d.slice(3+a,5+a)==="01"){
    S=K+"01".repeat(a+2)+S;h=observe(h,"1".repeat(a+2)+"101");clock+=32+12*a;d=d.slice(5+a);mixed++;max=Math.max(max,a);continue;
   }
  }
  break;
 }
 return {S,rem:d,kind:"d"+d,clock,mixed,max,tri,h};
}
function normalizedWide(u){
 let v=u,t=0;
 do {v=sweep(v.x,v.L,v.R);A(!v.hit);t+=v.clock;} while(v.R.startsWith(TSTART));
 return {v,t};
}
let u={x:"0",L:"",R:P},seen=0,mixed=0,max=0,moves=0;
const endings={}, outTag={};
function tag(r){
 const {d}=boot("0",r);
 return observe("QP:",d.slice(0,-2));
}
for(let i=0;i<73000;i++){
 A(!u.hit);
 if(u.x==="0"&&u.L.startsWith("1")&&!u.R.startsWith(TSTART)){
  const c=tape(u.x,u.L,u.R);
  const a=boot(u.x,u.R), b=reduce(a.d,a.S);
  A(a.d.endsWith("11")&&!/00|010/.test(a.d));
  walk(c,a.clock);
  boundary(c,3,"0",pairs(a.d)+u.L,a.S);
  walk(c,b.clock);
  boundary(c,b.kind==="thin"?0:3,b.kind==="thin"?"1":"0",pairs(b.rem)+u.L,b.S);
  let name=b.kind, finish=0;
  if(b.kind==="d11"){
   name="d11";finish=13;walk(c,finish);
   boundary(c,0,"0",u.L.slice(1),"10101"+b.S);
   const h=tag("10101"+b.S);
   A.equal(h,observe(b.h,"1"));
   outTag[h]=(outTag[h]??0)+1;
  } else if(b.kind==="thin"&&u.L==="10101"){
   name="thin20";finish=20;walk(c,finish);
   boundary(c,0,"0","","1010111011010"+b.S.slice(5));
  } else if(b.kind==="thin"&&u.L.startsWith("10101010101000")){
   name="thin28";finish=28;walk(c,finish);
   boundary(c,0,"0",u.L.slice(14),"1010111010111011010"+b.S.slice(5));
  } else if(b.kind==="d"&&u.L==="10101"){
   name="d30";finish=30;walk(c,finish);
   boundary(c,0,"0","","10101110101011"+b.S);
  } else {
   A.equal(i,821);name="thin46";finish=46;walk(c,finish);
   A.equal(c.q,0);A(!sides(c).R.startsWith(TSTART));A(sides(c).R.startsWith(P));
  }
  const {v,t}=normalizedWide(u);
  A.equal(a.clock+b.clock+finish,t);boundary(c,0,v.x,v.L,v.R);
  A(!v.L.includes("11")); if(v.L.startsWith("1")) console.log(JSON.stringify({retainsLeader:i,L:v.L,ending:name}));
  seen++;mixed+=b.mixed;max=Math.max(max,b.max);moves+=t;
  endings[name]=(endings[name]??0)+1;
 }
 u=sweep(u.x,u.L,u.R);
}
A.equal(seen,26);A.equal(mixed,597);A.equal(max,67);A.equal(moves,78555);
A.deepEqual(endings,{d11:17,thin20:5,thin28:2,d30:1,thin46:1});
let prepared=0;
for(let a=0;a<100;a++)for(let j=0;j<25;j++){
 const L=(j*331+791).toString(2), S="0"+(j*997+313).toString(2);
 const c=tape("0",pairs("101"+"1".repeat(a)+"01")+L,S);
 c.q=3;
 walk(c,32+12*a);boundary(c,3,"0",L,K+"01".repeat(a+2)+S);
 prepared++;
}
for(let j=0;j<120;j++){
 const L=(j*331+791).toString(2), S="0"+(j*997+313).toString(2);
 const c=tape("0","01011"+L,S);c.q=3;
 walk(c,13);boundary(c,0,"0",L,"10101"+S);
}
for(let j=0;j<120;j++){
 const L=(j*331+791).toString(2),c=tape("0","1"+L,P+"01".repeat(3*j+2));
 walk(c,14*j+23);A.equal(c.q,3);A.equal(sides(c).x,"1");A(!transition(c));
}
const obstruction = tape("0","","101011101010110101");
walk(obstruction,27);boundary(obstruction,0,"0","10101","1010111010101");
A.equal(tag(sides(obstruction).R),"escape");
walk(obstruction,29);boundary(obstruction,0,"0","1010110101","101011101");
console.log(JSON.stringify({seen,mixed,max,moves,endings,outTag,prepared,haltFamilyChecks:120,persistentPreparedSeam:[27,56]}));
