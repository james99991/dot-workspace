"use strict";
const A=require("node:assert/strict");
const {fullStep}=require("./f321-backward-reset.cjs");
const mod=(a,b)=>(a%b+b)%b;
function factor(A){
 let k=0n,U=A;
 while(U%4n===0n){U/=4n;k++;}
 return {k,U};
}
function polarity(a,d){
 return a===1n&&d===1n || (d%3n===1n&&a%2n===0n&&d%2n===1n) ||
   (d%3n===2n&&a%2n===d%2n);
}
function filters(a,d){
 if(d%2n===1n)return {old:true,extra:a%2n===0n||d%4n===1n};
 const {k,U}=factor(a+2n);
 const old=k>0n&&U%2n===1n&&U>=3n;
 if(!old||d<=2n)return {old,extra:true};
 return {old,extra:(a+d)%4n===(U-1n+6n*k)%4n};
}
const auth={steps:0,oddFirst:0,evenAbove:0,maxK:0,checkedPeels:0};
let a=1n,d=1n,history=[];
for(let i=0;i<200001;i++){
 const h=filters(a,d);
 A(h.old&&h.extra&&polarity(a,d));
 if(a%2n===1n)auth.oddFirst++;
 if(d>2n&&d%2n===0n){
  auth.evenAbove++;
  const {k,U}=factor(a+2n);
  let p=a,q=d;
  for(let j=0;j<Number(k);j++){
   A(q>2n&&q%2n===0n&&p>=6n&&(p-6n)%4n===0n);
   const from=(p-6n)/4n,where=q+3n*from;
   A.deepEqual(history[history.length-j-1],[from,where]);
   p=from;q=where;auth.checkedPeels++;
  }
  A.equal(p+2n,U);A.equal(p+q+6n*k,a+d);A.equal(q%4n,1n);
  auth.maxK=Math.max(auth.maxK,Number(k));
 }
 const n=fullStep(a,d);A(n);history.push([a,d]);if(history.length>128)history.shift();
 [a,d]=n;auth.steps++;
}
const halt={dValues:0,evenHighParentConsidered:0,oldReject:0,newReject:0,
 remainingAfterBoth:0,newRejectAfterPolarity:0};
for(let d=11n;d<=131072n;d+=4n){
 const e=(d-3n)/2n,p=3n*e+6n;
 A.deepEqual(fullStep(p,e),[d+1n,d,"H"]);
 const x=filters(p,e);halt.dValues++;halt.evenHighParentConsidered++;
 if(!x.old)halt.oldReject++;
 else if(!x.extra){halt.newReject++;if(polarity(d+1n,d))halt.newRejectAfterPolarity++;}
 else halt.remainingAfterBoth++;
 if(d%32n===27n)A(x.old&&!x.extra);
}
const phaseOne={cases:0,oldReject:0,newReject:0,remainingAfterBoth:0,forcedProgression:0};
for(let h=2n;h<=1024n;h+=4n){
 let a=8n*2n**h-6n-h,d=1n;
 const n=(a-4n)/2n;
 A.equal(a%4n,0n);
 A.deepEqual(fullStep(n,n),[a,d,"E"]);
 for(let i=0n;i<h;i++){
  const t=fullStep(a,d);A(t&&t[2]==="H");[a,d]=t;
 }
 A.equal(a,d+1n);A.equal(fullStep(a,d),null);
 if(n<=2n)continue;
 const f=filters(n,n);phaseOne.cases++;
 if(!f.old)phaseOne.oldReject++;
 else if(!f.extra)phaseOne.newReject++;
 else phaseOne.remainingAfterBoth++;
 if(h%32n===18n){A(f.old&&!f.extra);phaseOne.forcedProgression++;}
}
const example=[[33n,143n],[138n,44n],[92n,91n]];
A(example.slice(1).every(t=>polarity(...t)));
A.deepEqual(fullStep(...example[0]),[...example[1],"F"]);
A.deepEqual(fullStep(...example[1]),[...example[2],"H"]);
A.equal(fullStep(...example[2]),null);
A(filters(...example[1]).old&&!filters(...example[1]).extra);
const mixed=[];
for(const [m,r,h0,incr,cause] of [[2n,1n,33n,60n,"Equal d multiple of 3"],
 [1n,4n,12n,48n,"Equal d multiple of 3"],[1n,7n,313n,384n,"Equal parent even with odd valuation"]]){
 const records=[];
 for(let i=0n;i<8n;i++){
  const h=h0+i*incr,X=4n*2n**h,P=2n**r,Q=4n**m,N=2n*P*(Q-1n)+1n;
  const B=(2n*P-1n)*(X+6n*m)-r;
  A.equal(B%N,0n);
  let a=B/N+X-h-6n,d=1n;
  A.equal(a%4n,0n);
  const old=(a-4n)/2n;
  A.deepEqual(fullStep(old,old),[a,1n,"E"]);
  if(r===7n){A.equal((old+2n)%4n,2n);A(!filters(old,old).old);}
  else A.equal(old%3n,0n);
  for(const [z,k] of [["H",h],["F",m],["H",r]])for(let j=0n;j<k;j++){
   const t=fullStep(a,d);A(t&&t[2]===z);[a,d]=t;
  }
  A.equal(a,d+1n);A.equal(fullStep(a,d),null);
  records.push(Number(h));
 }
 mixed.push({m:Number(m),r:Number(r),cause,checkedIndices:records});
}
console.log(JSON.stringify({model:"F321 counter model; not a blank-tape verdict",auth,halt,phaseOne,
 preparedGate91:example.map(t=>t.map(Number)),mixed}));
