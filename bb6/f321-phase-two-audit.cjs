"use strict";
const A=require("node:assert/strict");
const {fullStep,resetPred}=require("./f321-backward-reset.cjs");
function evenExponent(a){
 let U=a+2n,k=0;
 while(U%4n===0n){U/=4n;k++;}
 return {k,U,ok:k>0&&U>=3n&&U%2n===1n};
}
const count={authenticEven:0,phaseTwo:0,oddValuationExcluded:0,progressionExcluded:0,
 preparedStops:0,priorOdd:0};
let a=1n,d=1n,k=0,u=null;
for(let i=0;i<200000;i++){
 const before={a,d};
 const n=fullStep(a,d);A(n);[a,d]=n;
 if(d%2n===0n){
  if(k===0){A(before.d%2n===1n);u=before.a+2n;count.priorOdd++;}
  else A(before.d>2n,"authentic phase-two anchor cannot continue even");
  k++;
  A(a+2n===(4n**BigInt(k))*u && u%2n===1n && u>=3n);
  count.authenticEven++;
  if(d===2n){A(fullStep(a,d)[2]==="H");count.phaseTwo++;}
 }else{k=0;u=null;}
}
const pure=[];
for(let h=3n;h<=1024n;h+=4n){
 let a=10n*(2n**h)-7n-h,d=2n;
 const initial=a;
 A(a%4n===2n);
 for(let i=0n;i<h;i++){const t=fullStep(a,d);A(t&&t[2]==="H");[a,d]=t;}
 A(a===d+1n);
 count.preparedStops++;
 if(!evenExponent(initial).ok) count.oddValuationExcluded++;
 if(h%16n===3n){
  A((initial+2n)%16n===8n);
  A(!evenExponent(initial).ok);count.progressionExcluded++;
 }
 if(h<=35n)pure.push({h:Number(h),a:initial.toString(),wouldOtherwisePass:evenExponent(initial).ok});
}
function backwards(a,d){
 const visited=new Set(),pending=[[a,d]];
 let nodes=0,removed=0;
 while(pending.length){
  const [a,d]=pending.pop(),key=a+","+d;
  if(visited.has(key))continue;
  visited.add(key);
  if(a===1n&&d===1n)return {root:true,nodes,checked:visited.size,removed};
  if(d===2n&&!evenExponent(a).ok){removed++;continue;}
  const inv=resetPred(a,d,{cap:1500000,maxWord:130});
  nodes+=inv.visited;
  if(!inv.complete)return {root:null,nodes,checked:visited.size,removed};
  for(const p of inv.pred.values())pending.push([p.a,p.d]);
 }
 return {root:false,nodes,checked:visited.size,removed};
}
const shortAncestry=[3n,7n,11n,15n,19n,23n].map(h=>{
 const a=10n*2n**h-7n-h;
 return {h:Number(h),a:String(a),...backwards(a,2n)};
});
console.log(JSON.stringify({model:"counter model; no blank verdict",count,pure,shortAncestry}));
