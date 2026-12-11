"use strict";
const A=require("node:assert/strict");
const {member,high,requestedOneFar}=require("./f321-direct-reset.cjs");
const {fullStep}=require("./f321-backward-reset.cjs");
const mod=(a,m)=>(a%m+m)%m;
function pm(a,n,m){
 let p=1n;
 while(n>0n){if(n%2n===1n)p=p*a%m;a=a*a%m;n/=2n;}
 return p;
}
function indexCycle(){
 const m=12289n,step=pm(2n,32256n,m);
 let P=pm(2n,20892n,m);
 const R=[];
 for(let j=0n;j<49156n;j++){
  const h=20892n+32256n*j;
  if((1081376n*P+193539n*h+16395600n)%m===0n)R.push(Number(j));
  P=P*step%m;
 }
 A.deepEqual(R,[4456,24219,30454,35269]);
 return R;
}
function rootPhaseAudit(){
 let a=1n,d=1n,n=0,phaseOne=0;
 for(;n<100000;n++){
  if(d===1n){
   A(a%128n!==56n&&a%128n!==88n&&a%512n!==24n);
   phaseOne++;
  }
  const p=fullStep(a,d);A(p);[a,d]=p;
 }
 return {steps:n,phaseOne};
}
function wide(){
 const j=4456n,{h,P}=member(j,9),q=requestedOneFar(j,12n,1n);
 A(q);
 const v=(q.p-6n)/4n,b=v+P-h-2n;
 A.deepEqual(high(b,1n,h-2n),[v,P-3n]);
 A.deepEqual(fullStep(v,P-3n),[q.p,1n,"M"]);
 const n=(b-4n)/2n;
 A.deepEqual(fullStep(n,n),[b,1n,"E"]);
 A.equal(n%1024n,(842n+336n*j)%1024n);
 A.deepEqual([n%1024n,n%3n,b%2048n],[970n,2n,1944n]);
 console.log(JSON.stringify({widePrepared:{j:Number(j),h:Number(h),nMod1024:970,nMod3:2,bMod2048:1944}}));
}

function determinantAudit(){
 let count=0;
 for(let j=0n;j<44n;j++){
  const h=20892n+32256n*j, P=1n<<h;
  for(const phase of [1n,2n])for(let q=0n;q<8n;q++){
   let g=(h+36n)/2n+11n*q;
   const residue=phase===1n?4n:7n;
   while(g%8n!==residue)g++;
   const D=phase===1n?25370689600n:38055493712n;
   const W=9513796623n*h+38054412336n*g+313965297372n;
   const R=1n<<(h-g),K=3n*(1n<<g)+1n;
   A(D*R<K&&3n*W<K);
   A.equal(mod(3n*(D*P+W),K),mod(3n*W-D*R,K));
   A.notEqual((D*P+W)%K,0n);
   count++;
  }
 }
 return count;
}
const out={indexClasses:indexCycle(),rootDiagnostic:rootPhaseAudit(),movingDeterminants:determinantAudit()};
console.log(JSON.stringify(out));
if(process.argv.includes("--wide"))wide();
