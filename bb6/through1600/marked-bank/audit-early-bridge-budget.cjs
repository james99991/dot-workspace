"use strict";
// Independent arithmetic check. It does not assert machine reachability
// or the provenance identity which supplies each actual fresh width.
const assert=require("node:assert/strict");
const g=26650273304640n, p=(i)=>4n**BigInt(i);
const f=(i)=>8n*(p(i)-1n)/3n;
const middle="213300233333231023323";
const ds="3".repeat(769)+middle+"1".repeat(334);
const prefix=[0n];
for(const d of ds)prefix.push(4n*prefix.at(-1)+BigInt(d));
for(let k=0;k<=334;k++){
 const i=790+k,n=k+1;
 const delta=p(i)-prefix[i];
 assert.equal(16n*delta,g*p(k)+f(n)+8n);
 const min=16n*p(i)+4n-16n*prefix[i]-6n;
 assert.equal(min,g*p(k)+f(n)+6n);
}
const q=315529120n+p(13)*f(336)+p(348)*g;
assert(q+512n<=16n*p(369));
console.log({freshChecks:335,sourceRailLow:790,sourceRailHigh:1124,margin:2,
 oldChecksReplaced:147,deficitAt790:String(p(790)-prefix[790]),largestFundedCoefficientDigits:q.toString().length});
