"use strict";
const A=require("node:assert/strict");
const {fullStep,outputs}=require("./f321-backward-reset.cjs");
const mod=(a,m)=>(a%m+m)%m;
// Unlike the large prepared ray, these use the least residue
// at each step. The affine intercept may be negative; the final
// explicit guarded replay is essential.
function exactLine(w){
 let u=1n,v=1n,a=1n,d=0n,offset=0n,stride=1n;
 for(const z of [...w].reverse()){
  if(z==="H"){
   const t=mod(1n-d,2n), D=(v*t+d-3n)/2n;
   offset+=stride*t;stride*=2n;
   [u,v,a,d]=[2n*u+v,v,u*t+a+D+2n,D];
  }else if(z==="F"){
   const t=mod((2n-a)*(u%4n),4n),B=(u*t+a-6n)/4n;
   offset+=stride*t;stride*=4n;
   [u,v,a,d]=[u,4n*v+3n*u,B,v*t+d+3n*B];
  }else throw Error(z);
 }
 A(offset>=0n&&offset<stride&&v>0n);
 return {u,v,a,d,offset,stride};
}
function wordBoundary(w){
 const L=exactLine(w), out=[];
 for(const d of [1n,2n]){
  const n=d-L.d;
  if(n<0n||n%L.v!==0n)continue;
  const t=n/L.v,a=L.a+L.u*t;
  if(a<0n)continue;
  let x=a,y=d,ok=true;
  for(const z of w){
   const f=fullStep(x,y);
   if(f?.[2]!==z){ok=false;break;}
   [x,y]=f;
  }
  if(!ok)continue;
  A.equal(y,L.offset+L.stride*t);
  A.equal(x,y+1n);
  const incoming=outputs(a,d);
  out.push({a,d,t,terminalD:y,preparedImage:incoming.length>0,blankSeed:a===1n&&d===1n});
 }
 return out;
}
function audit(){
 let n=0,local=0,reset=0,ph1=0,ph2=0, seed=0;
 const anchors=[], broad=[];
 for(let h=0;h<=15;h++)for(let v=0;v<2**h;v++){
  const w=h===0?"":v.toString(2).padStart(h,"0").replace(/0/g,"H").replace(/1/g,"F");
  for(const a of wordBoundary(w)){
   local++;
   if((a.d===1n&&a.a>=4n&&a.a%2n===0n)||(a.a>=6n&&a.a%4n===2n))
    broad.push([Number(a.a),Number(a.d)]);
   if(a.preparedImage){reset++;anchors.push([Number(a.a),Number(a.d)]);if(a.d===1n)ph1++;else ph2++;}
   if(a.blankSeed)seed++;
  }
  n++;
 }
 A.deepEqual(anchors,[[24,1],[70,2],[118,1],[500,1],[1266,2],[2034,1],
  [20462,2],[4666,1],[32750,1],[131052,1],[327658,2]]);
 A.deepEqual(broad,[[24,1],[70,2],[118,1],[64,1],[500,1],[1266,2],[2034,1],
  [8176,1],[20462,2],[4666,1],[32750,1],[131052,1],[327658,2]]);
 let x=1n,y=1n;
 for(let i=0;i<291;i++){
  A(!broad.some(([a,d])=>BigInt(a)===x&&BigInt(d)===y));
  const p=fullStep(x,y);A(p);[x,y]=p;
 }
 A.deepEqual([x,y],[513342n,1n]);
 A(broad.every(([a,d])=>BigInt(a+d)<x+y));
 // Independent forward walk of small actual E/M outputs. If the
 // next 15 H/F-only moves halt, the inverse line must find it.
 let forwardAnchors=0,forwardMatches=0;
 for(let d=1n;d<=2n;d++)for(let a=0n;a<4096n;a++){
  if(!outputs(a,d).length)continue;
  forwardAnchors++;
  let x=a,y=d,w="";
  for(let i=0;i<=15;i++){
   const p=fullStep(x,y);
   if(!p){
    const R=wordBoundary(w).find(q=>q.a===a&&q.d===d);
    A(R?.preparedImage&&R.terminalD===y);
    forwardMatches++;break;
   }
   if(i===15||p[2]==="E"||p[2]==="M")break;
   [x,y]=p;w+=p[2];
  }
 }
 console.log(JSON.stringify({words:n,guardedBoundaryCandidates:local,preparedResetImages:reset,ph1,ph2,seed,excludedListedAnchors:broad.length,forwardAnchors,forwardMatches}));
}
if(require.main===module)audit();
module.exports={exactLine,wordBoundary};
