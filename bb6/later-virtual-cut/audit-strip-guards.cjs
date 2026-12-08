// Usage: node audit-strip-guards.cjs projected-ledger.jsonl ...
// Finite counted-model guard check, not blank-tape reachability.
"use strict";
const A=require("node:assert/strict"),fs=require("node:fs");
const rows=new Map(), four=i=>4n**BigInt(i);
const broad=process.argv.includes("--startup-prefix");
const thin=broad||process.argv.includes("--through-thin");
const files=process.argv.slice(2).filter(x=>!["--through-thin","--startup-prefix"].includes(x));
for(const f of files)
 for(const line of fs.readFileSync(f,"utf8").trim().split("\n")){
  const t=JSON.parse(line);
  if(t.before?.length>=365 && !rows.has(t.index))rows.set(t.index,t);
 }
let seen=0;
for(const r of rows.values()){
 const w=r.before.map(BigInt),h=w.length,j=h-364,e=four(j+14);
 const marked=w[348];
 if(3n*marked+76250530n!==136n*e)continue;
 A(four(h+1)===BigInt(r.beforeScale));
 const Q=four(j+360), D0=four(j+13);
 const diff=w[0]+1n-1216n*Q;
 A(diff>=0n&&diff%2n===0n);
 const v=w.slice(1,-1).map((w,i)=>{
  const z=w-44n*four(h-3-i)-2n;
  A(z>=0n&&z%2n===0n);
  return z/2n;
 });
 const y=v[0],L=v.slice(1,347),m=v[347],R=v.slice(348,-2),g=v.at(-2),l=v.at(-1);
 A(L.length===346&&R.length===j+12&&g>=16777240n&&l>=8n);
 A(y>=8n*Q+1n);
 A(3n*(44n*e+2n*m+2n)+76250530n===136n*e);
 const weakR=R.map((w,i)=>(w-1n)/(96n*four(R.length-1-i))).reduce((a,b)=>a<b?a:b);
 const weakL=L.map((w,i)=>(w-1n)/(32n*D0*four(L.length-1-i))).reduce((a,b)=>a<b?a:b);
 const margin=R.map((w,i)=>w-96n*four(R.length-1-i)-1n).reduce((a,b)=>a<b?a:b);
 if(margin<(thin?33554432n:16777216n)) continue;
 if(thin) A(g>=33554456n&&l>=10n);
 if(broad) {
  A(y>=8n*Q+4n);
  A(L.every((v,i)=>v>=32n*D0*four(L.length-1-i)+4n));
 }
 A(weakR>=1n&&weakL>=1n);
 console.log(JSON.stringify({index:r.index,j,g:String(g),l:String(l),
  minimumExtraHalfCountOnNewerPacket:String(margin), normalizedGatesCheck:broad?"first 344 startup words":thin?"D2 through the short exit":"strip-strengthened D2 starting bounds",
  leftOfMarkRatio:String(weakL),rightOfMarkRatio:String(weakR)}));
 seen++;
}
A(seen>0);
