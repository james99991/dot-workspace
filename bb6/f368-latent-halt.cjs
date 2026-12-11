"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const P="101",Q="011",K=Q+P,T="01";
const trim=w=>w.replace(/0+$/,"");
const pairs=w=>[...w].map(b=>"0"+b).join("");
const at=(s,i)=>s[i]??"0";
function run(c,n){for(let i=0;i<n;i++)A(transition(c));return c;}
function expect(c,q,x,L,R){
 A.equal(c.q,q); A.deepEqual(sides(c),{x,L:trim(L),R:trim(R)});
}
function pairedExit(x,d,S){
 let i=0,t=0;
 if(x==="1"){
  while(at(d,i)==="1")i++;
  i++; t+=12*i; S=T.repeat(i)+S;
 }
 t+=at(d,i)==="1"?14:16;i++;S=K+S;
 for(;;){
  if(at(d,i)==="0"){
   return {clock:t+3,L:at(d,i+1)+pairs(d.slice(i+2)),R:P+S};
  }
  if(at(d,i+1)==="1"){
   t+=at(d,i+2)==="1"?8:10;
   i+=3;S=K+S;continue;
  }
  if(at(d,i+2)==="0"){
   t+=at(d,i+3)==="1"?20:22;
   i+=4;S=K+T+S;continue;
  }
  let a=0;
  while(at(d,i+3+a)==="1")a++;
  t+=32+12*a+(at(d,i+4+a)==="1"?0:2);
  i+=5+a; S=K+T.repeat(a+2)+S;
 }
}
let aligned=0,halts=0, moves=0;
for(const x of ["0","1"])for(let y=0;y<1024;y++)for(let g=0;g<6;g++){
 const d=y.toString(2).padStart(10,"0"),S=T+K.repeat(g)+P+(y*557+11).toString(2);
 const a=pairedExit(x,d,S);
 const c=run(tape(x,pairs(d),"1011"+S),a.clock);
 expect(c,0,"0",a.L,a.R);
 A(a.R.startsWith(P+K));
 A(a.R.endsWith(S));
 aligned++;moves+=a.clock;
}
let eof=0, symbolic=0,haltMoves=0;
for(let j=0;j<90;j++)for(let z=0;z<12;z++){
 const U=z===0?"":(z*331+791).toString(2);
 const marked="101011"+U,S=z===0?"":(z*397+477).toString(2);
 const R=z<5?"":P+S;
 const old=T.repeat(3*j+3)+R,w=T.repeat(3*j+4)+R;
 const c=tape("1","1000100010001"+U,"1011"+old);
 run(c,15); expect(c,0,"1","00010001"+U,P+P+P+old);
 run(c,12); expect(c,0,"0","010001"+U,P+P+T+P+old);
 run(c,17); expect(c,0,"0","1"+U,P+K+T.repeat(2)+P+old);
 run(c,27); expect(c,0,"0",marked,P+K+w);
 const cut=(z<5?48:46)+14*j;
 run(c,cut);expect(c,3,"0",marked,K.repeat(j+3)+(z<5?"":T+S));
 run(c,8);expect(c,3,"1",U,P+Q+K.repeat(j+3)+(z<5?"":T+S));
 A(!transition(c));halts++;haltMoves+=71+cut+8;
 if(z<5)eof++;else symbolic++;
}
console.log(JSON.stringify({aligned,moves,halts,eof,symbolic,haltMoves}));
