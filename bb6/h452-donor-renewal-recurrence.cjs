"use strict";
// Compare two finite exceptional episodes, including exact affine
// width bands. This is not a universal recurrence or a blank proof.
const A=require("node:assert/strict"),fs=require("node:fs");
const rows=new Map();
for(const p of process.argv.slice(2))
 for(const l of fs.readFileSync(p,"utf8").trim().split("\n")){
  const x=JSON.parse(l); A(!rows.has(x.index),"duplicate index"); rows.set(x.index,x);
 }
const K=2n**1514n,age=15250106n;
function band(i,field,lo,hi,base){
 const a=rows.get(i)[field].map(BigInt),b=rows.get(i+10)[field].map(BigInt);
 // Corrections of 3*w keep all arithmetic integral.
 for(let j=hi,c=base;j>=lo;j--,c=4n*c-3n*age)
  A.equal(3n*(b[j]-K*a[j]),(1n-K)*c,`${i}:${field}:${j}`);
 return hi-lo+1;
}
let checked=0;
for(const [i,inputWidths,outputWidths] of [[0,323,325],[1,326,328],[2,391,392],[3,538,539]]){
 const a=rows.get(i),b=rows.get(i+10);
 A.equal(a.before.length,inputWidths);A.equal(a.after.length,outputWidths);
 A.equal(b.before.length,inputWidths+757);A.equal(b.after.length,outputWidths+757);
 A.equal(BigInt(b.beforeScale),K*BigInt(a.beforeScale));
 A.equal(BigInt(b.afterScale),K*BigInt(a.afterScale));
}
checked+=band(0,"before",1,280,age);
checked+=band(0,"after",4,282,-30500200n);
checked+=band(1,"before",6,283,-30500200n);
checked+=band(1,"after",10,285,-76250530n);
checked+=band(2,"before",2,62,age);
checked+=band(2,"before",73,348,-76250530n);
checked+=band(2,"after",75,349,-122000836n);
checked+=band(3,"before",2,145,age);
checked+=band(3,"before",221,495,-122000836n);
checked+=band(3,"after",222,496,-122000836n);
for(const [i,debit] of [[0,11n],[1,13n],[10,11n],[11,13n]]){
 const {before,after}=rows.get(i);
 const limit=i<10?40:797;
 for(let j=1;j<=limit;j++)
  A.equal(2n*(BigInt(before.at(-1-j))-BigInt(after.at(-1-j))),debit*4n**BigInt(j+1));
}
console.log(JSON.stringify({exponentOffset:1514,wordOffset:757,
 comparedExceptionalReturns:4,exactAffineWordComparisons:checked}));
