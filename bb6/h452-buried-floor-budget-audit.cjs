"use strict";
const A=require("assert/strict"), fs=require("fs");
const {step}=require("./h452-frontier-big.cjs"),{skipCountOnly:skip}=require("./h452-fast-counted.cjs");
const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const big=x=>({q:x.q,l:x.l.map(([k,v])=>[k,BigInt(v)]),r:x.r.map(([k,v])=>[k,BigInt(v)])});
let s=big(seed.s),t=0n,k=0,last=0;
const words=a=>a.filter(([k])=>k==="W").map(x=>x[1]);
const W=words(s.r),m=W.length;
const pow=k=>4n**BigInt(k);
let duration=0n,adjust=0n,debit=0n;
const schedule=[];
for(;k<=298;k++){
 const x=skip(s),y=x??step(s); A(y);
 if(x){
   const R=words(s.r),age=R.length-m;
   A(age>=0); A.equal(R.at(-1),W.at(-1)+debit*pow(m-1));
   for(let j=0;j<m-1;j++) A.equal(R[age+j],W[j]-debit*pow(j));
   if(k===298){A.equal(s.l[0][1],3n);A.equal(s.l[1][1],1n);A.equal(s.l[2][0],"Z");break;}
   const tall=s.l[1][1]>1n,charge=tall?4n:2n;
   const C=(tall?18n:9n)*pow(age),off=tall?19n:13n;
   A.equal(x.ms,C*pow(m)-off);
   duration+=C;adjust-=off;debit+=charge*pow(age);
   schedule.push([k,age,tall?"tall":"short",debit.toString()]);
 }else adjust++;
 t+=x?.ms??1n;
 s=y;
}
A.equal(k,298); A.equal(t,duration*pow(m)+adjust);
console.log(JSON.stringify({m,schedule,duration:duration.toString(),adjust:adjust.toString(),debit:debit.toString(),outWords:words(s.r).length},null,2));
