"use strict";
const A=require("node:assert/strict");
// This is an explicit prepared family, not a reachable-from-blank test.
let first;
for(let k=0n;k<128n;k++){
  const h=48n*k+12n,X=4n*2n**h;
  A.equal((31n*X+182n)%97n,0n);
  const b=(31n*X+182n)/97n,a0=b+X-h-6n;
  A(a0>=4n); A.equal(a0%2n,0n);
  const p=(a0-4n)/2n;
  A.equal(2n*p+4n,a0);
  let a=a0,d=1n;
  for(let i=0n;i<h;i++){A(a>=d+2n);[a,d]=[a-d-2n,2n*d+3n];}
  A.equal(a+2n,b); A(d>=3n*a+1n);
  [a,d]=[4n*a+6n,d-3n*a];
  for(let i=0;i<4;i++){A(a>=d+2n);[a,d]=[a-d-2n,2n*d+3n];}
  A.equal(a,d+1n);
  if(k===0n)first={h:String(h),entry:String(a0),equalPredecessor:String(p),gate:[String(a),String(d)]};
}
console.log({preparedEqualFamily:128,first});
