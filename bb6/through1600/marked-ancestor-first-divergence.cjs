"use strict";
const A=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const repo=path.resolve(process.argv[2]);
const {step}=require(path.join(repo,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(repo,"h452-fast-counted.cjs"));
const rows=fs.readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse);
const phase=Number(process.argv[4]), change=BigInt(process.argv[5]);
const src=rows[2*phase].s;
const adapt=()=>({q:src.q,l:src.l.map(([k,v])=>[k,BigInt(v)]),r:src.r.map(([k,v])=>[k,BigInt(v)])});
let p=adapt(), q=adapt();
const a=q.l.flatMap(([k],i)=>k==="W"?[i]:[]).at(-800);
q.l[a][1]+=change;
const num=x=>String(x).length<14?String(x):(String(x).slice(0,8)+"e"+(String(x).length-1));
const width=xs=>xs.slice(0,10).map(([k,v])=>k+(v<40n?v:"h")).join(" ");
const kept=x=>({q:x.q,l:x.l.length,r:x.r.length,left:width(x.l),right:width(x.r)});
const signature=x=>[x?.q,x?.l?.length,x?.r?.length,!!x?.ffour,!!x?.along,!!x?.aodd,!!x?.apacket].join(":");
let t=0n,u=0n,firstDuration=null;
for(let i=0;i<2000000;i++){
 const x=skip(p), y=skip(q), p1=x??step(p), q1=y??step(q);
 const left=x?.ms??1n,right=y?.ms??1n;
 if(firstDuration===null && (left!==right||!!x!==!!y)) firstDuration={call:i,relativeTimes:[num(t),num(u)],advance:[num(left),num(right)]};
 if(signature(p1)!==signature(q1)||!p1||!q1){
   const diff=[];
   for(const side of ["l","r"]) for(let j=0;j<Math.min(p[side].length,q[side].length);j++){
     const [a,v]=p[side][j],[b,w]=q[side][j];
     if(a!==b||v!==w) diff.push({side,index:j,delta:num(w-v),before:[a,b]});
   }
   console.log(JSON.stringify({phase,change:String(change),firstDuration,firstShape:{call:i,relativeTimes:[num(t),num(u)],
      inputs:[kept(p),kept(q)],outputs:[p1?kept(p1):null,q1?kept(q1):null],differenceCount:diff.length,differences:diff.slice(0,10)}}));
   process.exit(0);
 }
 p={q:p1.q,l:p1.l,r:p1.r};q={q:q1.q,l:q1.l,r:q1.r};t+=left;u+=right;
}
A.fail("no divergence within call bound");
