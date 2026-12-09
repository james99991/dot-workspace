// Usage: node audit-quarter-guards.cjs projected-ledger.jsonl ...
// Finite counted-model checks, not authentic reachability.
"use strict";
const A=require("node:assert/strict"), fs=require("node:fs");
const F=d=>4n**BigInt(d);
const files=process.argv.slice(2);
A(files.length>0);
for(const f of files) for(const line of fs.readFileSync(f,"utf8").trim().split("\n")){
 const r=JSON.parse(line),w=r.before.map(BigInt),h=w.length,j=h-364;
 A(j>=17);
 const raw=w.slice(1,-1).map((w,k)=>{
  const t=w-44n*F(h-3-k)-2n;
  A(t>=0n&&t%2n===0n);
  return t/2n;
 });
 const y=raw[0], L=raw.slice(1,347).reverse(), R=raw.slice(348,-2).reverse();
 const g=raw.at(-2),l=raw.at(-1),mark=raw[347];
 const power=F(j+360), scale=1024n*power;
 const fullHeadShape=w[0]+1n>=1216n*power&&(w[0]+1n-1216n*power)%2n===0n;
 const fullHeadBudget=1045n*scale/8n<=3n*w[0]+775823n;
 const fullFirstOlderWord=y>=16n*power;
 const measuredRetainedDriftFailures=[], measuredExposedDriftFailures=[];
 if(Array.isArray(r.after)){
  A.equal(r.after.length,w.length+1);
  const out=r.after.map(BigInt);
  for(let depth=1;depth<=j+1;depth++){
   const before=w[w.length-1-depth], after=out[out.length-1-depth];
   if(before-after!==17n*F(depth)) measuredRetainedDriftFailures.push(depth);
  }
  for(let i=0;i<15;i++){
   const depth=j+i+2, shift=i>=13?1:0;
   const before=w[w.length-1-depth-shift], after=out[out.length-1-depth];
   const maximum=shift?51n*F(depth)+2n:17n*F(depth);
   if(before-after>maximum) measuredExposedDriftFailures.push(i);
  }
 }
 A(L.length===346&&R.length===j+12);
 A(y>=8n*F(j+360)+4n);
 A(3n*(44n*F(j+14)+2n*mark+2n)+76250530n===136n*F(j+14));
 A.equal(w[h-3],44n*4n+2n*g+2n);
 A.equal(w[h-2],44n+2n*l+2n);
 A(w[h-3]>=67109090n&&w[h-2]>=66n);
 for(let i=0;i<L.length;i++){
  const d=j+17+i,k=347-i;
  A.equal(w[k],44n*F(d-2)+2n*L[i]+2n);
  A(4n*(w[k]-2n)>=13n*F(d));
 }
 for(let i=0;i<R.length;i++){
  const d=i+4,k=h-d;
  A.equal(w[k],44n*F(d-2)+2n*R[i]+2n);
  A(i<11?w[k]>=7n*F(d)/2n+67108868n:4n*(w[k]-2n)>=15n*F(d));
 }
 // The strengthened kernel corridor identifies 17, not the existing
 // 15-quarter traversal guard, as the exact deep repair threshold.
 let minLeftRepairQuarter, minLeftRepairRawIndex;
 let minFullRepairQuarter, minFullRepairRawIndex;
 const fullRepairFailures=[];
 const leftRepairFailures=[];
 for(let i=10;i+1<j;i++){
  const d=i+4, k=h-d, c=4n*(w[k]-2n)/F(d);
  if(minLeftRepairQuarter===undefined||c<minLeftRepairQuarter){ minLeftRepairQuarter=c; minLeftRepairRawIndex=i; }
  if(c<17n) leftRepairFailures.push(i);
 }
 for(let i=10;i<R.length;i++){
  const d=i+4, k=h-d, c=4n*(w[k]-2n)/F(d);
  if(minFullRepairQuarter===undefined||c<minFullRepairQuarter){ minFullRepairQuarter=c; minFullRepairRawIndex=i; }
  if(c<17n) fullRepairFailures.push(i);
 }
 console.log(JSON.stringify({row:r.index,h,olderQuarterWords:L.length,
   newerQuarterWords:R.length-11,absoluteBottomChecks:13,verified:true,
   minLeftRepairQuarter:minLeftRepairQuarter.toString(),minLeftRepairRawIndex,leftRepairFailures,minFullRepairQuarter:minFullRepairQuarter.toString(),
   minFullRepairRawIndex,fullRepairFailures,fullRepairBottomOK:w[h-2]>=70n,fullHeadShape,fullHeadBudget,fullFirstOlderWord,
   measuredRetainedDriftFailures:Array.isArray(r.after)?measuredRetainedDriftFailures:null,
   measuredExposedDriftFailures:Array.isArray(r.after)?measuredExposedDriftFailures:null}));
}
