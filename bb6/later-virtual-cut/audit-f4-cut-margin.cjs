// Usage: node audit-f4-cut-margin.cjs proposed-second-cut.json ...
// A counted-model fixture audit, not a proof of authentic reachability.
"use strict";
const A=require("node:assert/strict"), fs=require("node:fs");
const files=process.argv.slice(2);
A(files.length>0);
for(const f of files){
 const {j,A:words}=JSON.parse(fs.readFileSync(f,"utf8"));
 A(Number.isSafeInteger(j)&&j>=3&&words.length===j+366);
 const window=words.slice(j-2,j+17).map((w,k)=>BigInt(w)-4n*4n**BigInt(j-2+k));
 A.equal(window.length,19);
 const min=window.reduce((a,b)=>a<b?a:b);
 A(min>=8589934595n);
 console.log(JSON.stringify({f,j,confirmedWords:19,minimumMarginDigits:min.toString().length}));
}
