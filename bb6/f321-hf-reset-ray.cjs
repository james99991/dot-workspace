"use strict";
const A=require("node:assert/strict");
const {literal}=require("./f321-hf-interval.cjs");
const max=(x,y)=>x>y?x:y,min=(x,y)=>x<y?x:y;
function resetRay(d,maxA,n){
  const found=new Map();let visited=0;
  function rec(offset,h,v,lo,hi,j,word){
    if(lo>hi)return;
    visited++;
    const c=2n*h-1n,k=offset+1n+2n*v;
    if(k%c===0n&&k/c>=lo&&k/c<=hi){
      A(!found.has(k/c));found.set(k/c,{j,word});
    }
    if(j>=n)return;
    const H=(k+1n+c-1n)/c;
    const F=(4n*v+offset+3n)/(4n*h-1n);
    rec(offset+1n,2n*h-1n,2n*v+offset,max(lo,H),hi,j+1,word+"H");
    rec(offset+6n,4n*h,4n*v,lo,min(hi,F),j+2,word+"F");
  }
  rec(d+2n,1n,0n,2n,maxA,0,"");
  return {found,visited};
}
if(require.main===module)for(const d of [1n,2n]){
  const n=96,maxA=100000n,{found,visited}=resetRay(d,maxA,n);
  let trueImage=0,mixed=0,length=0;
  for(let a=2n;a<=maxA;a++){
    A.equal(found.get(a)?.j??null,literal(a+d+2n,a,n,true));
    const q=found.get(a);
    if(q){
      if(d===1n?(a>=8n&&a%2n===0n):(a>=12n&&a%4n===0n))trueImage++;
      if(q.word.includes("F"))mixed++;
      length=Math.max(length,q.j);
    }
  }
  console.log({d:String(d),visited,terminal:found.size,trueImage,mixed,maxTerminalBits:length});
}
module.exports={resetRay};
