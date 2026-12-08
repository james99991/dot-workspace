"use strict";
const A=require("node:assert/strict"), fs=require("node:fs");
const R=new Map(), four=i=>4n**BigInt(i);
for(const file of process.argv.slice(2))
 for(const line of fs.readFileSync(file,"utf8").trim().split("\n")){
  const x=JSON.parse(line);
  if(x.before&&x.after&&!R.has(x.index)) R.set(x.index,x);
 }
const old=(r,k,d)=>BigInt(r[k].at(-d));
function check(i,k,expected) {
 const a=R.get(i),b=R.get(i+9); A(a&&b,"need rows "+i+" and "+(i+9));
 const L=a[k].length;
 A.equal(b[k].length-L,596);
 A.equal(old(a,k,1),old(b,k,1));
 let d=2;
 for(;d<L;d++) if(old(a,k,d)-old(b,k,d)!==2119n*four(d)) break;
 if(expected!=null)A.equal(d-1,expected);
 return d-1;
}
const checks=[];
for(let i=28;i<=35;i++)
 for(const k of ["before","after"])
  checks.push({index:i,stage:k,unchangedBottom:1,geometricSuffixEnd:check(i,k)});
const dMax=check(30,"after",1990), row=R.get(30);
const next=[];
for(let d=2;d<=dMax;d++){
 const D=four(d),w=old(row,"after",d)-3n*2119n*D;
 A(w>=2n);
 const q=(w-2n)*4n/D;
 next.push({d,q,cycles:q/14n,left:q%14n});
}
next.sort((a,b)=>a.cycles===b.cycles?a.d-b.d:(a.cycles<b.cycles?-1:1));
A.deepEqual(next.slice(0,2),[{d:1147,q:430n,cycles:30n,left:10n},{d:1148,q:1326n,cycles:94n,left:10n}]);
for(let i=0;i<8;i++){
 const j=BigInt(i);
 A.deepEqual(next[i],{d:1147+i,q:430n+896n*j,cycles:30n+64n*j,left:10n});
}
const out={checks,forecast:{label:"conditional old-suffix projection after row 57, not a blank-tape proof",usualGap:146,
 first:next[0],next:next[1]}};
console.log(JSON.stringify(out,(_,x)=>typeof x==="bigint"?String(x):x,2));
