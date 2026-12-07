// Finite indexing for the exact prepared/blank witnesses. Not a nonhalt proof.
"use strict";
const {start,step}=require("./h452-frontier.cjs");
const N=+(process.argv[2]||5e6);
if(N<1||!Number.isSafeInteger(N))throw new Error("positive safe-integer sample required");
const is=(s,i,t,n)=>s[i]?.[0]===t&&(n===undefined||s[i]?.[1]===n);
const o=(s,i,n)=>is(s,i,"O",n), z=(s,i,n)=>is(s,i,"Z",n), w=(s,i,n)=>is(s,i,"W",n);
const oddO=(s,i)=>o(s,i)&&s[i][1]%2===1;
const x=(l,i)=>z(l,i,1)&&o(l,i+1,1);
const eo=(l,i)=>w(l,i)&&l[i][1]%2===0&&oddO(l,i+1);
const kd=(l,i)=>(w(l,i,1)||w(l,i,2))&&z(l,i+1,1)&&w(l,i+2);
const big=(l,i)=>w(l,i)&&l[i][1]>=3&&l[i][1]%2===1&&z(l,i+1,2)&&w(l,i+2);
const eD=(l,i)=>(o(l,i,2)||o(l,i,3))&&z(l,i+1,1)&&kd(l,i+2) || [i,i+1].some(j=>(j===i||o(l,i,1))&&x(l,j)&&w(l,j+2,2)&&z(l,j+3,1)&&w(l,j+4));
const eEven=(l,i)=>o(l,i,2)&&z(l,i+1,1)&&eo(l,i+2)||[i,i+1].some(j=>(j===i||o(l,i,1))&&x(l,j)&&(eo(l,j+2)||z(l,j+2,1)&&eo(l,j+3)));
const eThree=(l,i)=>[i,i+1].some(j=>(j===i||o(l,i,1))&&z(l,j,1)&&w(l,j+1,3)&&oddO(l,j+2));
const eBig=(l,i)=>(o(l,i,2)||o(l,i,3))&&big(l,i+1);
const clock=(r,add)=>o(r,0)&&r[0][1]>=2&&add%2===0||o(r,0,1)&&w(r,1)&&o(r,2)&&(r[1][1]+add)%2===0;
const rightBuild=(r,k)=>o(r,0)&&r[0][1]>=2&&k%2===0||o(r,0,1)&&w(r,1)&&o(r,2)&&(r[1][1]+k)%2===0;
function classesAt(s,hit) {
 const {q,l,r}=s;
 for(let j=0;j<l.length;j++) if(z(l,j)){
   if(w(l,j+1,1)&&o(l,j+2))hit("wide",j);
   if(o(l,j+1,1)&&(l[j][1]>1||x(l,j+2)))hit("pair",j);
   if(big(l,j+1))hit("largeOddBareFactor",j);
 }
 if(q===4){
  const j=o(l,0,1)?1:0;
  if(z(l,j,2)&&o(l,j+1,1)||z(l,j,1)&&w(l,j+1,1)&&o(l,j+2))hit("short",j);
  if(eD(l,0))hit("rawDonor");
  if(eBig(l,0))hit("largeOddDonor");
 }
 if(q===0&&o(l,0,1)&&w(r,0)&&r[0][1]%2===1){
  if(z(l,1,2)&&w(l,2)&&r[0][1]>=3)hit("A-sweep-zero");
  if(w(l,1)&&l[1][1]%2===0&&z(l,2,2)&&w(l,3))hit("A-sweep-even");
 }
 if(q===2&&o(l,0,2)){
  if(w(l,1)&&o(l,2)&&(l[2][1]>=5&&l[2][1]%2===1||l[2][1]===4&&eo(l,3))&&rightBuild(r,l[1][1]))hit("frontier-bothOdd");
  const g=w(l,1)?2:1, add=g===2?l[1][1]:0;
  if(z(l,g,2)&&w(l,g+1)&&(l[g+1][1]>1||!oddO(l,g+2))&&clock(r,add))hit("frontier-preparatory");
  for(let j=1;j<=l.length;){
   if(eEven(l,j))hit("frontier-even",j);
   if(eThree(l,j))hit("frontier-three",j);
   if(w(l,j))j++;
   else if(o(l,j,1)&&w(l,j+1))j+=2;
   else break;
  }
 }
}
function scan(N) {
 let s=start(),i=0,p=null,t=1;
 const counts={},first={};
 function hit(name,j=-1){counts[name]=(counts[name]||0)+1;first[name]??={i,t,j,s,p};}
 for(;i<N&&s;i++){
  classesAt(s,hit);
  p=s;s=step(s);if(s)t+=s.k;
 }
 return {scanned:i,counts,first};
}
module.exports={classesAt,scan};
if(require.main===module)console.log(JSON.stringify(scan(N),null,2));
