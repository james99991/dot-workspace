"use strict";
const A=require("node:assert/strict"),fs=require("node:fs");
const R=new Map();
for(const f of process.argv.slice(2))
 for(const l of fs.readFileSync(f,"utf8").trim().split("\n")){
  const x=JSON.parse(l); if(x.before&&x.after&&!R.has(x.index))R.set(x.index,x);
 }
const old=(r,k,d)=>BigInt(r[k].at(-d));
for(const i of [12,21,30,39]){
 const root=R.get(i);A(root&&R.has(i-1)&&R.has(i-2),"missing ledger rows at "+i);
 const d=root.before.length-348, D=4n**BigInt(d), E=D/2n;
 const t=old(R.get(i-2),"before",d),a=old(R.get(i-2),"after",d);
 const b=old(R.get(i-1),"before",d),c=old(R.get(i-1),"after",d),m=old(root,"before",d);
 A.equal(R.get(i-2).before.length-d,280);
 A.equal(R.get(i-2).after.length-d,282);
 A.equal(R.get(i-1).before.length-d,283);
 A.equal(R.get(i-1).after.length-d,285);
 A.equal(6n*t,10n*E+30500212n);
 A.equal(a,4n*t+12n*E-30500208n);
 A.equal(b,a-7n*E);
 A.equal(c,4n*b+400n*E+15250090n);
 A.equal(m,c-63n*7n*E);
 A.equal(3n*m+76250530n,17n*E);
 console.log(JSON.stringify({markedRow:i,depth:d,ancestorRows:[i-2,i-1],ages:[1,63],checks:"all exact widths and both fitted repair maps agree"}));
}
