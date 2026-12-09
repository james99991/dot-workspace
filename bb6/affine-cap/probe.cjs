"use strict";
const A=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const repo=path.resolve(process.argv[2]);
const {step}=require(path.join(repo,"h452-frontier-big.cjs"));
const {skip}=require(path.join(repo,"h452-fast-counted.cjs"));
const {i,s:src}=JSON.parse(fs.readFileSync(process.argv[3],"utf8").split("\n")[0]);
const tokens=t=>t.map(([tag,w])=>[tag,BigInt(w)]);
let s={q:src.q,l:tokens(src.l),r:tokens(src.r)}, clock=BigInt(i);
const str=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
let result=null;
for(let c=0;c<48000;c++){
  const g=skip(s,null,true,false);
  if(g?.ffour) {
    const rails = s.r.slice(2,-1).flatMap(([tag,w],k)=>tag==="W"?[[2+k,w-2n,6n*4n**BigInt(k/2)]]:[]);
    rails.unshift([-1,s.l[3][1]-1n,2n]);
    const sorted=rails.slice().sort((a,b)=>a[1]/a[2]<b[1]/b[2]?-1:a[1]/a[2]>b[1]/b[2]?1:0);
    const [z,w,d]=sorted[0];
    const [j,w1,d1]=sorted[1];
    const base=w/d;
    if(base < 2n || w1/d1-base > 400n) { s=g; clock+=g.ms; continue; }
    // Move the two limiting reserves in opposing directions, first aligning
    // their quotient to the original minimum. No other word is changed.
    const parity = sorted.slice(0,2).every(t=>t[2]%2n===0n);
    A(parity);
    const xs=[];
    const stride=27n*4n**BigInt((s.r.length-1)/2);
    for(let x=-2n;x<=2n;x++){
      const n=base-(x<0n?-x:x);
      if(!n)continue;
      const l=s.l.slice(),r=s.r.slice();
      for(const [idx,delta] of [[z,d*x],[j,d1*(base-w1/d1-x)]]){
        if(idx<0)l[3]=["W",l[3][1]+delta];else r[idx]=["W",r[idx][1]+delta];
      }
      const out=skip({q:s.q,l,r},null,true,false);
      A(out?.ffour);
      A.equal(out.ms,stride*n);
      xs.push([x,n]);
    }
    result={clock,call:c,base,storedWidths:s.r.slice(2).filter(([k])=>k==="W").map(([,v])=>v-1n),leftHalf:(s.l[3][1]-1n)/2n,limits:sorted.slice(0,2),otherCaps:sorted.slice(2).map(([,v,p])=>v/p),xs};
    break;
  }
  s=g??step(s); A(s); clock+=g?.ms??1n;
}
A(result);
console.log(str(result));
