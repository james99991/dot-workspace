"use strict";
// Arithmetic on the published canonical base, not an actual-tape
// transport theorem. Input is H452FifthCanonicalBudget.lean itself.
const A=require("node:assert/strict"),fs=require("node:fs");
const code=fs.readFileSync(process.argv[2],"utf8");
const vals=s=>Array.from(s.matchAll(/[0-9]+/g),m=>BigInt(m[0]));
const left=vals(code.match(/def fifthCanonicalLeft : List Nat := \[([\s\S]*?)\]/)[1]);
const [a0,b0,c0,d0,p0,...old]=vals(code.match(/def fifthCanonicalBase : H452Normalize33Tape :=\s*⟨([\s\S]*?)⟩/)[1]);
A.equal(left.length,1141);A.equal(old.length,151);
const p=i=>4n**BigInt(i);
const reserve=i=>4n*p(i)-4n;
const sweep=(c,R)=>R.map((w,i)=>w+(i===R.length-1?1n:-1n)*c*p(i));
let [a,b,c,d]=[a0,b0,c0,d0],writes=[];
for(const e of left){
 writes.push(2n*a+1n);
 [a,b,c,d]=[b-1n,c,d-1n,e];
}
const aged=writes.reverse().map((w,i)=>w-reserve(i));
const bank=aged.concat(sweep(reserve(left.length),[2n*p0+13n,...old])).slice(7);
const physical=sweep(4128752n,bank).map(w=>w+1n);
A.equal(physical.length,1286);
const band=(lo,hi,floor)=>{
 let min=null,at=null;
 for(let i=lo;i<=hi;i++){
  const q=physical[i]/p(i);
  if(min===null||q<min){min=q;at=i;}
  A(physical[i]>=floor*p(i),"band underfunded at stored rail "+i);
 }
 return {lo,hi,min:String(min),at,required:String(floor)};
};
const out=[band(0,1135,8388626n),band(1137,1285,2097168n)];
let cap=null,at=null;
for(let i=0;i<aged.length;i++){
 const q=(aged[i]-1n)/(4n*p(i));
 if(cap===null||q<cap){cap=q;at=i;}
}
console.log({preparedCanonicalLowerArithmetic:true,bands:out,depositOnlyCap:String(cap),bottleneckAgeIndex:at,thresholdToTransfer:"still needs exact width provenance"});
