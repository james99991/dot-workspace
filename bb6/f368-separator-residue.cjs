"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides,sweep}=require("./f368-two-sweep.cjs");
const P="101",Q="011",K=Q+P,T="1011",J=K+"01".repeat(3),I="01";
const trim=w=>w.replace(/0+$/,"");
const pairs=w=>[...w].map(b=>"0"+b).join("");
const aTape=(x,L,R)=>tape(x,L,R);
function run(c,m){
 for(let j=0;j<m;j++)A(transition(c));
 return c;
}
function equal(c,q,x,L,R){
 A.equal(c.q,q); A.deepEqual(sides(c),{x,L:trim(L),R:trim(R)});
}
function cut(n,r,L,S){
 const j=Math.floor(r/3),m=Math.floor(n/2),base=K.repeat(j)+I+S;
 if(r%3===0){
  if(n%2===0) return {clock:56*m+14*j+6,q:3,x:"0",L:"0101"+L,R:J.repeat(m)+base};
  return {clock:56*m+14*j+42,q:0,x:"1",L,R:T+I.repeat(3)+J.repeat(m)+base};
 }
 if(r%3===1)return {clock:16*n+14*j+16,q:3,x:"0",L,R:K.repeat(n+j+1)+I+S};
 if(n===0)return {clock:14*j+18,q:3,x:"0",L:"01"+L,R:K.repeat(j+1)+I+S};
 return {clock:6*n+14*j+21,q:0,x:"0",L:"1"+pairs(("110".repeat(n-1)+"111").slice(1))+L,R:P+K.repeat(j+1)+I+S};
}
const counts={scan:0,cut:0,stops:0,guard9:0,a1Wide:0,a1Thin:0};
for(let n=0;n<=20;n++)for(let r=0;r<40;r++)for(let z=0;z<20;z++){
 const L=z===0?"":((z*773+913)%2048).toString(2);
 const S=z===0?"":((z*397+477)%4096).toString(2);
 const R=P+K.repeat(n)+I.repeat(r)+P+S;
 const b=6*n+2*r+6, digits=n===0?"1".repeat(r+2):"1".repeat(r+1)+"0"+"110".repeat(n-1)+"111";
 const c=run(aTape("0",L,R),b);equal(c,3,"0",pairs(digits)+L,I+S);counts.scan++;
 const a=cut(n,r,L,S);
 run(c,a.clock-b);equal(c,a.q,a.x,a.L,a.R);counts.cut++;
 if(n===0&&r%3===2&&L.startsWith("1")){
  run(c,3);A.equal(c.q,3);A.equal(sides(c).x,"1");A(!transition(c));counts.stops++;
 }
}
for(let n=0;n<40;n++)for(let z=0;z<20;z++){
 const U=z===0?"":((z*187+197)%2048).toString(2), S=z===0?"":((z*197+737)%4096).toString(2);
 const c=aTape("0","10101"+"0".repeat(9)+U,I+S); c.q=3;
 equal(run(c,57),0,"0","10101"+U,P+K+I+S);counts.guard9++;
 const bs=Array.from({length:n},(_,i)=>(i+z)%3===0?"0":"1");
 const left=bs.map(b=>"01010"+b).join("").slice(1);
 const clock=9+bs.reduce((t,b)=>t+(b==="0"?10:8),0),S0=I+S;
 const d=z%2?"1":"0";
 if(n){equal(run(aTape("1",left+"000"+d+U,T+S0),clock+3),0,"0",d+U,P+K.repeat(n)+P+S0);counts.a1Wide++;}
 equal(run(aTape("1",left+(n?"01000":"1000")+d+U,T+S0),clock+6),0,d,U,P+P+K.repeat(n)+P+S0);counts.a1Thin++;
}
const miss=aTape("0","10101"+"0".repeat(8)+"1",K);miss.q=3;
run(miss,30);A.equal(sides(miss).x,"1");
run(miss,27);A.equal(sides(miss).L,"101");
function seps(R){
 let j=R.startsWith("10110")?4:3,c=0;
 for(;j<R.length;){
  if(R.slice(j,j+2)==="01"){j+=2;continue;}
  if(R.slice(j,j+4)==="1101"){j+=4;continue;}
  A.equal(R.slice(j,j+3),P); j+=3;c++;
 }
 return c;
}
const births=[];let gone=0,kept=0,max=0;
let u={x:"0",L:"",R:P};
for(let i=0;i<73000;i++){
 const v=sweep(u.x,u.L,u.R);A(!v.hit);
 const a=seps(u.R),b=seps(v.R);
 max=Math.max(max,a,b);
 if(a>b)gone+=a-b;
 if(a&&a===b)kept++;
 if(b>a){
  A.equal(b-a,1);A(u.R.startsWith("10110"));
  if(i!==9147){
   A.equal(u.x,"1");A(u.L.startsWith("1"));
   let d="0"+u.L,gs=[];
   while(d.startsWith("01010")&&d.length>=6){gs.push(d[5]);d=d.slice(6);}
   A(gs.length>0&&d.padEnd(3,"0").startsWith("000"),JSON.stringify({i,d,gs}));
   A.equal(v.R,P+K.repeat(gs.length)+P+u.R.slice(4));
   const clock=12+gs.reduce((t,v)=>t+(v==="0"?10:8),0);
   A.equal(v.clock,clock);equal(run(aTape(u.x,u.L,u.R),clock),0,v.x,v.L,v.R);
  }
  births.push(i);
 }
 u=v;
}
A.equal(gone,9);A.equal(kept,1);A.equal(max,1);
A.deepEqual(births,[857,9147,13420,13826,14211,15167,20969,29751,39311]);
console.log(JSON.stringify({counts,births,gone,kept,max}));
