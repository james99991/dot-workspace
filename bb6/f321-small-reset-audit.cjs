"use strict";
const A=require("node:assert/strict");
const {resetRay}=require("./f321-hf-reset-ray.cjs");
const maxA=100000n,maxTotal=maxA+4n;
const rays=[undefined, resetRay(1n,maxA,96).found,resetRay(2n,maxA,96).found];
let a=1n,d=1n,n=0,anchors=0;
while(a+d+4n<=maxTotal){
  A(a!==d+1n);
  const old=a+d+4n;
  let reset=false;
  if(d+2n<=a)[a,d]=[a-d-2n,2n*d+3n];
  else if(a===d){[a,d]=[2n*a+4n,1n];reset=true;}
  else if(3n*a+1n<=d)[a,d]=[4n*a+6n,d-3n*a];
  else{[a,d]=[4n*a+6n,(d-a)%2n===0n?2n:1n];reset=true;}
  n++;
  A(a+d+4n>old);
  if(reset&&a+2n<=maxA){A(!rays[Number(d)].has(a+2n));anchors++;}
}
console.log({n, a:String(a),d:String(d),T:String(a+d+4n),anchors,passed:true});
