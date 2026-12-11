"use strict";
const A=require("node:assert/strict");
const {fullStep}=require("./f321-backward-reset.cjs");
const mod=(a,m)=>(a%m+m)%m;
function make(w){
 let u=1n,v=1n,a=1n,d=0n,c=1n;
 for(const z of [...w].reverse()){
  if(z==="H"){
   const t=6n+(1n-d%2n), D=(v*t+d-3n)/2n;
   [u,v,a,d,c]=[2n*u+v,v,u*t+a+D+2n,D,3n-c];
  }else{
   const t=8n+mod((2n-a)*(u%4n),4n),B=(u*t+a-6n)/4n;
   [u,v,a,d]=[u,4n*v+3n*u,B,v*t+d+3n*B];
  }
  A(u%2n===1n&&v%2n===1n&&v%3n===1n);
 }
 return {u,v,a,d,c};
}
function example(w,M){
 const {u,v,a,d,c}=make(w);
 const t=12n*M+mod(((c===1n?1n:5n)-d)*(v%12n),12n);
 return [u*t+a,v*t+d];
}
function verify(a,d){
 A(d%3n===1n&&d%2n===1n&&a%2n===0n||d%3n===2n&&a%2n===d%2n);
 if(a%2n===1n)A.equal(d%4n,1n);
 if(d%2n===0n){
  let q=a+2n,k=0;while(q%4n===0n){q/=4n;k++;}
  A(k>=1&&q>=3n&&q%2n===1n);
 }
}
function test(w,M){
 let [a,d]=example(w,M),moves=0;A(M<=a&&M<=d);
 verify(a,d);
 for(const z of w){
  const next=fullStep(a,d);A.equal(next?.[2],z);[a,d]=next;
  verify(a,d);moves++;
 }
 A.equal(a,d+1n);A(M<=d);A.equal(fullStep(a,d),null);return moves;
}
function audit(){
 let n=0,m=0;
 for(let h=0;h<=11;h++)for(let j=0;j<2**h;j++){
  const w=h===0?"":j.toString(2).padStart(h,"0").replace(/0/g,"H").replace(/1/g,"F");
  m+=test(w,3n);n++;
 }
 let x=0x9cebaf13;
 for(let j=0;j<35;j++){
  let w="";for(let i=0;i<256;i++){x^=x<<13;x^=x>>>17;x^=x<<5;w+=(x&1)?"H":"F";}
  m+=test(w,10n**300n);n++;
 }
 console.log(JSON.stringify({words:n,guardedMoves:m}));
}
if(require.main===module)audit();
module.exports={make,example};
