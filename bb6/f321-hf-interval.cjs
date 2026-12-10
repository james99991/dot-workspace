"use strict";
// Exact interval and terminal sieve in (T,A) coordinates.
const A=require("node:assert/strict");
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
function leaves(T,n,terminal=false){
  const found=[];
  function rec(t,j,p,v,lo,hi){
    if(lo>hi)return;
    if(terminal){
      const need=t+1n+2n*v, den=2n*p;
      if(need%den===0n && need/den>=lo && need/den<=hi)
        found.push([need/den,need/den,j]);
    }
    if(j>=n){if(!terminal)found.push([lo,hi,j]);return;}
    rec(t+1n,j+1,2n*p,2n*v+t,
        max(lo,(2n*v+t+2n+2n*p-1n)/(2n*p)),hi);
    rec(t+6n,j+2,4n*p,4n*v,
        lo,min(hi,(4n*v+t+3n)/(4n*p)));
  }
  rec(T,0,1n,0n,2n,T-3n);
  return found;
}
function literal(T,a,n,terminal=false){
  for(let j=0;;){
    if(terminal && 2n*a===T+1n)return j;
    if(j>=n)return terminal ? null : j;
    if(2n*a>=T+2n){a=2n*a-T;T++;j++;}
    else if(4n*a<=T+3n){a*=4n;T+=6n;j+=2;}
    else return null;
  }
}
function expand(L){
  const S=new Map();
  for(const [lo,hi,j] of L)for(let a=lo;a<=hi;a++){A(!S.has(a));S.set(a,j);}
  return S;
}
function test(){
  let count=0;
  for(let T=5n;T<=180n;T++)for(let n=1;n<=12;n++){
    const L=expand(leaves(T,n));
    const Q=expand(leaves(T,n,true));
    for(let a=2n;a<=T-3n;a++){
      A.equal(L.get(a)??null,literal(T,a,n));
      A.equal(Q.get(a)??null,literal(T,a,n,true));count++;
    }
  }
  console.log(count+" exact comparisons agree (both survival and terminal gate)");
  for(const n of [8,16,20]){
    const L=leaves(2n**BigInt(n),n);
    console.log("dyadic",n,L.length,String(L.reduce((x,[a,b])=>x+b-a+1n,0n)));
  }
}
if(process.argv[2]==="--selftest")test();
module.exports={leaves,literal};
