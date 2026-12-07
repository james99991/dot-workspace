"use strict";
const {skip}=require("./h452-fast-counted.cjs");
const {step,start}=require("./h452-frontier-big.cjs");
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
const p=(L,i,t,n)=>L[i]?.[0]===t&&(n==null||L[i][1]===n);
function covered(r){
 if(!p(r,0,"W",2n)||!p(r,1,"O",2n)||!p(r,2,"W")||r[2][1]<4n||r[2][1]%2n||r.length<5||r.length%2===0)return false;
 let charge=8n;
 for(let j=3;j<r.length;j+=2){
  if(!p(r,j,"O",2n)||!p(r,j+1,"W")||r[j+1][1]%2n||r[j+1][1]<(j===r.length-2?2n:charge+2n))return false;
  charge*=4n;
 }
 return true;
}
let i=0n,k=1n,s=start(),calls=0,saved=0n;
if(process.argv[4]){
 const {i:j,k:t,s:x}=JSON.parse(require("node:fs").readFileSync(process.argv[4],"utf8"));
 i=BigInt(j);k=BigInt(t);
 const ints=L=>L.map(([tag,v])=>[tag,BigInt(v)]);
 s={q:x.q,l:ints(x.l),r:ints(x.r)};
}
const startAt=Date.now(),limit=BigInt(process.argv[2]??"100000000000"),ms=Number(process.argv[3]??60000);
while(i<limit){
 const {q,l,r}=s;
 if(q===4&&p(l,0,"O",3n)&&p(l,1,"W")&&l[1][1]>=3n&&l[1][1]%2n===1n&&p(l,2,"Z",2n)&&p(l,3,"W")){
  const ok=covered(r);
  console.log(ser({event:ok?"donor":"uncovered",i,k,l,r}));
  if(!ok)break;
 }
 let j=skip(s,limit-i);
 if(j&&i+j.ms<=limit){s=j;i+=j.ms;k+=j.k;saved+=j.ms-1n;}
 else{
  const v=step(s);
  if(!v){console.log(ser({event:"stopCandidate",i,k,s}));break;}
  s=v;i++;k+=s.k;
 }
 if((++calls%65536===0)&&Date.now()-startAt>=ms)break;
}
console.log(ser({event:"checkpoint",i,k,saved,calls,s}));
