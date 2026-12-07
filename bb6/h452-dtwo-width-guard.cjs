"use strict";
// Check the exact input of the Lean first-arc theorem on donor
// logs. This checks only given observed states, not future access.
const fs=require("node:fs"),assert=require("node:assert/strict");
const ws=d=>d.l.filter(([t])=>t==="W").map(x=>BigInt(x[1]));
const exact=(token,t,w)=>token?.[0]===t&&BigInt(token[1])===w;
function guardD2(d){
 const {l,r}=d,a=ws(d),h=a.length;
 if(h<4||l.length!==2*h+1||!exact(l[0],"O",3n)||!exact(l.at(-1),"O",2n)||!exact(l.at(-2),"W",2n))return null;
 const N=4n**BigInt(h+1);
 if(r.length!==5||![["W",2n],["O",2n],["W",N],["O",2n],["W",10n]].every(([t,w],j)=>exact(r[j],t,w)))return null;
 const slack=[];
 for(let j=0;j<h-1;j++){
  if(l[1+2*j]?.[0]!=="W"||!exact(l[2+2*j],"Z",2n))return null;
  const debit=N/4n**BigInt(j+1), minimum=debit+(j===0?1n:2n);
  const x=a[j]-minimum;
  if(x<0n||x%2n!==0n)return null;
  slack.push(x/2n);
 }
 return {N,h,slack};
}
const files=process.argv.slice(2);
if(files.length){
 const records=files.flatMap(p=>fs.readFileSync(p,"utf8").trim().split("\n").filter(Boolean).map(JSON.parse))
   .filter(d=>d.event==="donor").sort((a,b)=>BigInt(a.i)<BigInt(b.i)?-1:BigInt(a.i)>BigInt(b.i)?1:0);
 let tested=0,pairs=0,misses=0;
 for(const [j,d] of records.entries()){
  if(d.r.length!==5)continue;
  const g=guardD2(d);if(!g){misses++;continue;}
  tested++;
  const after=records[j+1];if(!after)continue;
  const {N,h}=g;
  assert.equal(BigInt(after.i)-BigInt(d.i),450n*N+24n*BigInt(h)+4438n);
  const target=[2n,2n,2n*N-26n,2n,98n,2n,16n*N-30n,2n,130n];
  assert.deepEqual(after.r.map(([,w])=>BigInt(w)),target);
  assert.deepEqual(after.r.map(([t])=>t),target.map((_,j)=>j%2?"O":"W"));
  assert.deepEqual(ws(after),ws(d).map((w,j)=>j===h-1?w:w-N/4n**BigInt(j+1)+(j===0?2n:0n)));
  pairs++;
 }
 console.log(JSON.stringify({exactTheoremInputs:tested,verifiedSuccessors:pairs,otherD2Inputs:misses}));
} else {
 for(const h of [4,5,8,14,24,64]){
  const N=4n**BigInt(h+1), D=j=>N/4n**BigInt(j+1);
  const slack=Array.from({length:h-1},(_,j)=>BigInt(j*j));
  const l=[["O",3n],...slack.flatMap((s,j)=>[["W",D(j)+2n*s+(j===0?1n:2n)],["Z",2n]]),["W",2n],["O",2n]];
  const r=[["W",2n],["O",2n],["W",N],["O",2n],["W",10n]];
  assert.deepEqual(guardD2({l,r}),{N,h,slack});
  l[1][1]-=2n;assert.equal(guardD2({l,r}),null);
 }
 console.log("H452: checked six exact geometric guard encodings and tight negative controls");
}
