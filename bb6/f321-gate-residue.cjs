"use strict";
// Bounded backward congruence sieve; each successful leaf means no residue
// predecessor, not "we ran out of budget." Sound only while d>2, see bound.
const A=require("node:assert/strict");
const {fullStep}=require("./f321-backward-reset.cjs");
const rem=(x,m)=>(x%m+m)%m;
function rejects(a,d,m){
 if(m<4)return false;
 const high=(d%2===1),far=((a+2)%4===0);
 if(high){
  const y=(d-3)/2,u=m/2;
  if(!rejects(rem(a+y+2,u),rem(y,u),u))return false;
 }
 if(far){
  const x=(a-6)/4,u=m/4;
  if(!rejects(rem(x,u),rem(d+3*x,u),u))return false;
 }
 return true;
}
function exactCut(a,d,k){
 if(d<=2n||k===0)return false;
 return (!(d%2n===1n)||exactCut(a+(d-3n)/2n+2n,(d-3n)/2n,k-1))&&
 (!(a>=6n&&a%4n===2n)||exactCut((a-6n)/4n,d+3n*((a-6n)/4n),k-1));
}
function report(max){
 let last=[];
 const result=[];
 for(let k=2;k<=max;k++){
  const m=2**k,count={cut:0,new:0},closed=[];
  for(let d=0;d<m;d++){
   const cut=rejects((d+1)%m,d,m);
   closed[d]=cut;
   if(cut){
    count.cut++;
    if(k===2||!last[d%(m/2)])count.new++;
    if(m<=2048||d%4093===0){
     const x=BigInt(6*m+d);
     A(exactCut(x+1n,x,k));
    }
   }else if(k>2)A(!last[d%(m/2)],"a refinement cannot lose a proof");
  }
  last=closed;
  result.push({modulus:m,closed:count.cut,newlyResolvedResidues:count.new,residueExamples:closed.flatMap((ok,i)=>ok?[i]:[]).filter(i=>i%2===1).slice(0,12)});
 }
 let a=1n,d=1n;
 for(let j=0;j<50000;j++){A(a!==d+1n);[a,d]=fullStep(a,d);}
 console.log(JSON.stringify({analysis:"sufficient structural rejections, no blank verdict",result}));
}
if(require.main===module)report(Number(process.argv[2]??16));
module.exports={rejects};
