"use strict";
const A=require("node:assert/strict");
const {collect,asDFA,dom,pre,cap,commonWord,accept,product,complement,minimize,and,target}=require("./h452-fork-aa-reader.cjs");
const union=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const bands=["1110010","11100111"];
function family(count){
 const lefts=bands.map(g=>"0010"+"110".repeat(count-1)+g);
 const groups=collect(6,2,["1111"],["0101","1010"],lefts);
 let d=groups.map(asDFA).map((a,q)=>and(a,dom[q]));
 for(let i=0;i<4;i++){
  const p=pre(d,dom,cap);
  const x=p.map((a,q)=>commonWord(a,complement(d[q])));
  A(!accept(d[0],"#0"));
  if(x.every(s=>s===null)){
   A.equal(commonWord(target(lefts),complement(d[2])),null);
   console.error(JSON.stringify({count,round:i,states:d.map(a=>a.t.length)}));
   return d;
  }
  d=d.map((a,q)=>union(a,p[q]));
 }
 throw Error("No valid certificate");
}
const a=family(2),b=family(3);
console.log(JSON.stringify(a.map((x,q)=>union(x,b[q]))));
