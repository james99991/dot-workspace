"use strict";
// Inspect the deep-word renewal at calendar event 9, and probe
// prepared near-edge depletions. No result here assumes blank ancestry.
const fs=require("node:fs"),A=require("node:assert/strict");
const {step}=require("./h452-frontier-big.cjs"),{skip}=require("./h452-fast-counted.cjs");
const W=x=>["W",x],O=x=>["O",x],Z=x=>["Z",x];
const is=(r,i,k,n)=>r[i]?.[0]===k&&(n===undefined||r[i][1]===n);
const cfg=(N,a)=>({q:4,l:[O(3n),W(a[0]),...a.slice(1).flatMap(w=>[Z(2n),W(w)]),O(2n)],
 r:[W(2n),O(2n),W(N),O(2n),W(10n)]});
function isD2({q,l,r}){
 return q===4&&r.length===5&&is(r,0,"W",2n)&&is(r,1,"O",2n)&&is(r,2,"W")&&
   is(r,3,"O",2n)&&is(r,4,"W",10n)&&l.length>=5&&l.length%2===1&&
   is(l,0,"O",3n)&&is(l,1,"W")&&l[1][1]>=3n&&
   l.at(-1)[0]==="O"&&l.at(-1)[1]===2n&&l.at(-2)[1]===2n&&
   l.slice(2,-1).every(([k,n],i)=>i%2?k==="W"&&n>=2n&&n%2n===0n:k==="Z"&&n===2n);
}
function replay(s,cap){
 let t=0n;
 for(let i=1;i<=cap;i++){
  const g=skip(s),b=g??step(s);
  if(!b)return {status:"model-stop",calls:i-1,t,s};
  t+=g?g.ms:1n;s=b;
  if(isD2(s))return {status:"returned",calls:i,t,s};
 }
 return {status:"call-cap",calls:cap,t,s};
}
const json=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const rows=fs.readFileSync(process.argv[2],"utf8").trim().split("\n").map(JSON.parse);
const row=rows.find(x=>x.index===9);
A(row,"Need event 9: resume the depletion calendar from the previous event ledger");
const [N,M]=[row.beforeScale,row.afterScale].map(BigInt),a=row.before.map(BigInt),b=row.after.map(BigInt);
A.equal(N,2n**1644n);A.equal(M,2n**1600n);
A.equal(a.length,821);A.equal(b.length,799);
A.equal(a.at(-1),2n);A.equal(b.at(-1),2n);
A.equal(a.at(-6),9408n);A.equal(b.at(-6),166000894784n);
for(let j=1;j<=3;j++) A.equal(a.at(-1-j)-b.at(-1-j),3n*4n**BigInt(j+1));
for(let j=8;j<=32;j++) {
 // (after - before) / D = 549781655744/262144 + 916608*(j-8).
 const D=4n**BigInt(j+1);
 A.equal((b.at(-1-j)-a.at(-1-j))*262144n,D*(549781655744n+262144n*916608n*BigInt(j-8)));
}
console.log(json({event:9,rightIndex5Before:a.at(-6),rightIndex5After:b.at(-6),
  rightIndex1to3Debit:"3D",verifiedRenewalStripe:[8,32]}));
if(!process.env.H452_RENEWAL_PROBES)process.exit(0);
const probes=JSON.parse(process.env.H452_RENEWAL_PROBES);
for(const [j,value,restore] of probes){
 const xs=a.slice(); if(restore)xs[xs.length-6]=14338n;
 if(j)xs[xs.length-j-1]=BigInt(value);
 const out=replay(cfg(N,xs),3000000);
 const ys=out.s.l.filter(([k])=>k==="W").map(([,w])=>w);
 const outExp=out.status==="returned"?out.s.r[2][1].toString(2).length-1:null;
 console.log(json({j,value,restore,status:out.status,calls:out.calls,
  outExp,words:ys.length,bottom:ys.slice(-8),time:out.t}));
 if(j===0){
  A.equal(out.status,"returned");A.deepEqual(ys,b);
  A.equal(out.t,BigInt(row.relativeTime));A.equal(out.s.r[2][1],M);
 }
 if(out.status==="model-stop"&&process.env.H452_RENEWAL_STOP_PREFIX)
  fs.writeFileSync(process.env.H452_RENEWAL_STOP_PREFIX+"-"+j+"-"+value+".json",json(out));
}
