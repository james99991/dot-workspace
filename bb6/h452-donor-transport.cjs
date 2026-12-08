"use strict";
// Audit word transport at a prepared D2-to-D2 return. The packet
// ledger is produced by h452-depletion-calendar.cjs.
const fs=require("node:fs"),assert=require("node:assert/strict");
const {step}=require("./h452-frontier-big.cjs"),{skip}=require("./h452-fast-counted.cjs");
const W=x=>["W",x],O=x=>["O",x],Z=x=>["Z",x];
const cfg=(N,a)=>({q:4,l:[O(3n),W(a[0]),...a.slice(1).flatMap(w=>[Z(2n),W(w)]),O(2n)],
 r:[W(2n),O(2n),W(N),O(2n),W(10n)]});
function isD2(s){
 const {q,l,r}=s;
 return q===4&&r.length===5&&r[0][0]==="W"&&r[0][1]===2n&&r[1][0]==="O"&&r[1][1]===2n&&
   r[2][0]==="W"&&r[3][0]==="O"&&r[3][1]===2n&&r[4][0]==="W"&&r[4][1]===10n&&
   l.length>=5&&l.length%2===1&&l[0][0]==="O"&&l[0][1]===3n&&l[1][0]==="W"&&l[1][1]>=3n&&
   l.at(-1)[0]==="O"&&l.at(-1)[1]===2n&&l.at(-2)[1]===2n&&
   l.slice(2,-1).every(([tag,v],i)=>i%2===0?tag==="Z"&&v===2n:tag==="W"&&v>=2n&&v%2n===0n);
}
function replay(s,max=3000000){
 let t=0n;
 for(let i=0;i<max;i++){
  const g=skip(s),next=g??step(s);
  assert(next,"no macro successor before expected return");
  t+=g?g.ms:1n;s=next;
  if(isD2(s))return {N:s.r[2][1],width:s.l.filter(([k])=>k==="W").map(([,w])=>w),t,calls:i+1};
 }
 throw Error("counted-model replay cap");
}
function expectedSuffix(row,first,num,den){
 const a=row.before.map(BigInt),b=row.after.map(BigInt),N=BigInt(row.beforeScale),M=BigInt(row.afterScale);
 const offset=b.length-a.length;
 assert.equal(N,4n**BigInt(a.length+1));assert.equal(M,4n**BigInt(b.length+1));
 for(let i=first;i<a.length-1;i++){
  const j=i+offset, d=N/4n**BigInt(i+1);
  assert(j>=0);
  assert.equal(d,M/4n**BigInt(j+1));
  assert.equal((a[i]-b[j])*den,num*d);
 }
 assert.equal(a.at(-1),2n);assert.equal(b.at(-1),2n);
 return a.length-first-1;
}
const rows=fs.readFileSync(process.argv[2],"utf8").trim().split("\n").filter(Boolean).map(JSON.parse);
const stripes=[
 [4,2,1n,1n],
 [5,3,11n,2n],
 [6,7,5n,2n],
 [7,14,7n,2n],
 [8,602,7n,2n],
];
for(const [index,first,num,den] of stripes){
 const z=rows.find(x=>x.index===index);
 if(!z)continue;
 console.log(JSON.stringify({index,matchedSuffix:expectedSuffix(z,first,num,den),debitFactor:num+"/"+den}));
 if(process.env.H452_TRANSPORT_PROBE!=="1")continue;
 const a=z.before.map(BigInt), b=z.after.map(BigInt),N=BigInt(z.beforeScale),M=BigInt(z.afterScale),t=BigInt(z.relativeTime);
 for(const [k,d] of [[first,2n],[(first+a.length-2)>>1,10n],[a.length-2,2n]]){
  const A=a.slice(),B=b.slice();A[k]+=d;B[k+b.length-a.length]+=d;
  const r=replay(cfg(N,A));
  assert.equal(r.N,M);
  assert.equal(r.t,t);
  assert.deepEqual(r.width,B);
  expectedSuffix({...z,before:A,after:B},first,num,den);
 }
 console.log(JSON.stringify({index,perturbations:3,unchangedClock:true,unchangedElapsedTime:true}));
}
if(process.env.H452_HEAD_PROBE==="1"){
 const z=rows.find(x=>x.index===4),a=z.before.map(BigInt),b=z.after.map(BigInt);
 const N=BigInt(z.beforeScale),t=BigInt(z.relativeTime);
 for(const d of [2n,4n]){
  const A=a.slice();A[0]+=d;
  const r=replay(cfg(N,A));
  if(d===2n)assert.notEqual(r.N,N);
  else{
   assert.equal(r.N,N);
   assert.equal(r.t-t,864n);
   b[0]+=48n;b[1]-=12n;
   assert.deepEqual(r.width,b);
  }
  console.log(JSON.stringify({headAdded:String(d),outputExponent:r.N.toString(2).length-1,outputWords:r.width.length}));
 }
}
