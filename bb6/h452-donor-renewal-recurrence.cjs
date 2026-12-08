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
const required=[[0,323,325],[1,326,328],[2,391,392],[3,538,539]];
const later=[[4,539,539],[5,539,544],[6,544,541],[7,549,546],[8,643,638]]
 .filter(([i])=>rows.has(i)&&rows.has(i+10));
for(const [i,inputWidths,outputWidths] of [...required,...later]){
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
 comparedExceptionalReturns:required.length+later.length,exactAffineWordComparisons:checked}));

if(rows.has(25)){
 const D=j=>4n**BigInt(j+1);
 const width=(a,j)=>BigInt(a.at(-1-j));
 const check=(a,b,len,cost)=>{
  A(a.length>len&&b.length>len);
  for(let j=1;j<=len;j++) A.equal(4n*(width(a,j)-width(b,j)),BigInt(cost)*D(j));
 };
 const T=2n**1192n;
 const fields=["before","after"];
 let compared=0;
 for(let i=10;i<=18&&rows.has(i+9);i++){
  const a=rows.get(i),b=rows.get(i+9);
  for(const f of fields){
   A.equal(b[f].length-a[f].length,596);
   A.equal(BigInt(b[f+"Scale"]),T*BigInt(a[f+"Scale"]));
  }
  compared++;
 }
 const costs=[22,26,17,3,4,22,10,14,14];
 const ordinary=[281,1,63,146,0,0,0,8,97];
 const widthSpan=[797,797,797,1145,1293,1292,1293,1291,797];
 for(let k=0;k<compared;k++){
  const i=10+k,j=19+k;
  // Eight hundred inherited words in the first episode versus
  // a deeper retained tail in the next, with the same debit.
  check(rows.get(i).before,rows.get(i).after,widthSpan[k],costs[k]);
  check(rows.get(j).before,rows.get(j).after,widthSpan[k]+596,costs[k]);
  A.equal(BigInt(rows.get(j).beforeScale),BigInt(rows.get(j-1).afterScale)*4n**BigInt(ordinary[k]));
  check(rows.get(j-1).after,rows.get(j).before,Math.min(widthSpan[k]+596,rows.get(j-1).after.length-2),14*ordinary[k]);
 }
 const q=ordinary.reduce((a,b)=>a+14*b,0)+costs.reduce((a,b)=>a+b,0);
 A.equal(q,8476);
 const j=1146,w=width(rows.get(18).after,j);
 const quarters=4n*w/D(j);
 A.equal(quarters,39229n);
 A.equal(quarters/BigInt(q),4n);
 check(rows.get(18).after,rows.get(18+compared).after,1393,
   ordinary.slice(0,compared).reduce((a,b)=>a+14*b,0)+costs.slice(0,compared).reduce((a,b)=>a+b,0));
 const fullAffordable=quarters/BigInt(q);
 const preFourth=costs.slice(0,3).reduce((a,b)=>a+b,0)
   +ordinary.slice(0,3).reduce((a,b)=>a+14*b,0);
 const prior=fullAffordable*BigInt(q)+BigInt(preFourth);
 const remaining=4n*w-prior*D(j);
 const affordableFourth=(remaining-8n)/(14n*D(j));
 A.equal(prior,38799n);
 A.equal(affordableFourth,30n);
 A(affordableFourth<BigInt(ordinary[3]));
 console.log(JSON.stringify({exponentOffset:1192,wordOffset:596,comparedExceptionalReturns:compared,
   hypothesizedFixedEpisodeDebit:q,exampleRightIndex:j,maxWholeRepeatsWithoutRenewal:Number(fullAffordable),
   // Earlier guard failures or renewal can invalidate the schedule.
   maxOrdinaryBeforeFourthExceptionInFifthRepeat:Number(affordableFourth)}));
}
