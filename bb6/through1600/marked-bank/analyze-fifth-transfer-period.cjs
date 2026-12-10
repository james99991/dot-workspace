"use strict";
// Prepared route diagnostic. Detect repeated right-bank length increments.
const A=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const row=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:row.s.q,l:row.s.l.map(([k,w])=>[k,BigInt(w)]),r:row.s.r.map(([k,w])=>[k,BigInt(w)])};
const L=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng)) s.l[L.at(-1-Number(d))][1]=BigInt(w);
const captures=[];
let runs=new Map(), sample=[], high=0,last=null,k=0n,h=[];
for(let j=0;j<=42762;j++){
 const z=skip(s),y=z??step(s); A(y);
 const m=s.r.reduce((a,[k])=>a+Number(k==="W"),0);
 const windows=[4999,42520,42685];
 for(const start of windows)if(start<=j&&j<=start+33){
   const fmt=([k,w])=>[k,String(w)];
   captures.push({start,j,q:s.q,clk:String(z?.ms??1n),l:s.l.slice(0,8).map(fmt),r:s.r.slice(0,18).map(fmt),
      rightCount:m,totalLeft:s.l.length,taggedRight:s.r.filter(x=>x[0]==="W").slice(0,5).map(fmt)});
 }
 const l=s.l.reduce((a,[k])=>a+Number(k==="W"),0);
 if(m>high){
   if(last&&j>=5000){
     const key=last.m+"->"+m;
     const code=h.join("");
     const a=runs.get(code)??{count:0,first:last.j,last:null,firstLength:key,lastLength:null};
     Object.assign(a,{count:a.count+1,last:last.j,lastLength:key});
     runs.set(code,a);
     if(last.j>=42500)sample.push({from:last.j,to:j,m,l,code,dtStart:String(k-last.k).slice(0,20)});
   }
   high=m; last={j,m,k,l};h=[];
 }
 h.push(z? (z.ffour?"f":z.apacket?"p":z.aodd?"o":z.along?"a":s.l[1]?.[1]>=4n?"T":"s"):String(s.q));
 k+=z?.ms??1n;
 s=y;
}
const summary=[...runs].sort((a,b)=>b[1].count-a[1].count).slice(0,15);
console.log(JSON.stringify({summary,sample,captures}));
