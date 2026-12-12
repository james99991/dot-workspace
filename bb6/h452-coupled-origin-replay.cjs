"use strict";
const A=require("node:assert/strict");
const code="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA";
const tab=code.replaceAll("_","").match(/.{3}/g);
const P="1110110", W="1011001";
function cfg(q,L,R){
 const ones=new Set();
 [...L].forEach((b,i)=>{if(b==="1")ones.add(-i);});
 [...R].forEach((b,i)=>{if(b==="1")ones.add(i+1);});
 return {q,head:0,ones};
}
function run(z,n){
 for(let k=0;k<n;k++){
   const a=tab[2*z.q+Number(z.ones.has(z.head))];
   A.notEqual(a,"---");
   if(a[0]==="1")z.ones.add(z.head);else z.ones.delete(z.head);
   z.head+=a[1]==="R"?1:-1; z.q=a.charCodeAt(2)-65;
 }
 return z;
}
function exact(z,expected){
 A.equal(z.q,expected.q);
 A.deepEqual(new Set([...z.ones].map(x=>x-z.head)),expected.ones);
}
const tails=["","1","101001","0".repeat(12)+"1","1011100101","1".repeat(25),"0001000101","0010010"];
let cases=0,moves=0;
for(let j=1;j<=12;j++)for(let m=0;m<=7;m++)
for(const L0 of ["110010","1110010","1100111","11100111"])
for(let t=0;t<tails.length;t++){
 const L=L0+tails[t],R=W.repeat(m)+tails[(t+j+m)%tails.length];
 const entry=cfg(0,"010110"+P.repeat(j-1)+L,"10100001"+R);
 run(entry,7);
 exact(entry,cfg(2,"00"+P.repeat(j)+L,"00001"+R));
 run(entry,6);
 exact(entry,cfg(2,P.repeat(j)+L,W+R));
 run(entry,7*j);
 exact(entry,cfg(2,L,W.repeat(j+1)+R));
 cases++;moves+=13+7*j;
}
console.log(JSON.stringify({cases,moves}));
