"use strict";
const A=require("node:assert/strict");
const {resetRay}=require("./f321-hf-reset-ray.cjs");
function exact(ts,d,h,m) {
  let a=ts-d-4n;
  for(let i=0n;i<h;i++){A(a>=d+2n);[a,d]=[a-d-2n,2n*d+3n];}
  for(let i=0n;i<m;i++){A(d>=3n*a+1n);[a,d]=[4n*a+6n,d-3n*a];}
  A(a===d+1n);
}
let n=0;
for(let h=4n;h<=1000n;h+=6n){
  const X=2n**h;
  A.equal((32n*X-1n)%7n,0n);
  const ts=(32n*X-1n)/7n-h, atEqual=(ts-9n)/2n;
  A(atEqual>=1n); A.equal(2n*atEqual+4n,ts-5n);
  exact(ts,1n,h,1n);
  n++;
}
const samples=[];
for(const d of [1n,2n]){
  const {found}=resetRay(d,200000n-d-2n,96);
  for(const [a,q] of found){
    if(!/^H*F+$/.test(q.word))continue;
    const h=q.word.indexOf("F");
    A.equal(d,1n); A.equal(h%3,1); A.equal(q.word.length-h,1);
    const ts=a+d+2n;
    A.equal(ts,(32n*2n**BigInt(h)-1n)/7n-BigInt(h));
    samples.push([String(ts),h]);
  }
}
A.equal(samples.length,5);
console.log({preparedEqualFamily:n,oneSwitchUpTo200000:samples});
