"use strict";
const A=require("node:assert/strict");
const t="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function init(q,L,R) {
 const bits=new Set();
 [...L].forEach((b,i)=>{if(b==="1")bits.add(-i);});
 [...R].forEach((b,i)=>{if(b==="1")bits.add(i+1);});
 return {q,h:0,bits};
}
function run(z,n){
 for(let i=0;i<n;++i){
  const op=t[2*z.q+Number(z.bits.has(z.h))];A.notEqual(op,"---");
  if(op[0]==="1")z.bits.add(z.h);else z.bits.delete(z.h);
  z.h+=op[1]==="R"?1:-1;z.q=op.charCodeAt(2)-65;
 }
}
function eq(z,q,L,R){
 const target=init(q,L,R);
 A.equal(z.q,q);
 A.deepEqual(new Set([...z.bits].map(x=>x-z.h)),target.bits);
}
const tails=["","1","101001","0".repeat(12)+"1","1011100101","1".repeat(25),"0001000101","0010010"];
let relay=0,fork=0,moves=0;
function audit(U,d){
 for(const m of [1,3,7,9])for(const stem of ["1100","11100"])for(const R of tails){
  const G=stem+"1".repeat(m)+"0"+tails[(m+R.length)%tails.length];
  const W=U+G,X=W.slice(2);
  A.equal(W.slice(0,2),"11");
  const a=init(2,"001"+X,"100"+R);
  run(a,3);eq(a,0,"01"+X,"1000"+R);
  run(a,2);eq(a,2,"00"+W,"00"+R);
  const c=6+U.length+m+(stem==="1100"?6:7);
  run(a,c); A.equal(a.q,5); A(!a.bits.has(a.h)); relay++;moves+=5+c;
  const b=init(2,"00"+W,"01000"+R);
  run(b,1);eq(b,0,"010"+W,"1000"+R);
  run(b,2);eq(b,2,"00"+"110"+W,"00"+R);
  run(b,c+3); A.equal(b.q,5); A(!b.bits.has(b.h)); fork++;moves+=6+c;
 }
 if(d){audit(U+"1110",d-1);audit(U+"110",d-1);}
}
audit("",6);
console.log(JSON.stringify({relay,fork,moves}));
let banks=0, bankMoves=0;
for(const n of [0,1,2,7,31,128,1000])for(const L of tails)for(const R of tails){
 const P="100".repeat(n+1)+"0"+R;
 const long=init(2,"001"+L,"10"+P);
 run(long,5);eq(long,2,"0011"+L,"0"+P);
 const relay=init(2,"00"+L,"0100"+P);
 run(relay,3);eq(relay,2,"00110"+L,"0"+P);
 banks+=2;bankMoves+=8;
}
console.log(JSON.stringify({banks,bankMoves}));
let longBB=0,longBBMoves=0;
for(const n of [1,2,7,31,128,1000])for(const B of [4,5])for(const odd of [1,3,7,25])for(const R of tails){
 const L=tails[(B+odd+R.length)%tails.length];
 const W="110".repeat(B)+"11100"+"1".repeat(odd)+"0"+L;
 const P="100".repeat(n+1)+"0"+R;
 const z=init(2,"001"+W.slice(2),"10"+P);
 run(z,5);eq(z,2,"00"+W,"0"+P);
 run(z,3*n);eq(z,2,"00"+"110".repeat(n)+W,"01000"+R);
 run(z,3);eq(z,2,"00"+"110".repeat(n+1)+W,"00"+R);
 const c=6+3*(n+B+1)+odd+7;
 run(z,c); A.equal(z.q,5); A(!z.bits.has(z.h));
 longBB++;longBBMoves+=8+3*n+c;
}
console.log(JSON.stringify({longBB,longBBMoves}));
