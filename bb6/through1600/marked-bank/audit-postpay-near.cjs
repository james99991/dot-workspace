"use strict";
// Prepared route diagnostic only. Group bank-growth intervals to find repeats.
const A=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const row=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:row.s.q,l:row.s.l.map(([k,w])=>[k,BigInt(w)]),r:row.s.r.map(([k,w])=>[k,BigInt(w)])};
const L=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng)) s.l[L.at(-1-Number(d))][1]=BigInt(w);
let T=0n,prevL=0,prevR=0,lStart=42796,rStart=42796,bigEvents=[],blocks={},previousSign=0,lRoute="",rRoute="";
const focus=[];
const hit=(side,route,from,j,len)=>{
 if(route.length>240)return;
 const key=side+":"+route;
 const t=blocks[key]??{count:0,first:from,last:0,min:Infinity,max:0};
 t.count++;t.last=j;t.min=Math.min(t.min,len);t.max=Math.max(t.max,len);blocks[key]=t;
}
for(let j=0;j<=43500;j++){
 const z=skip(s),y=z??step(s);if(!y)throw Error("unexpected stop "+j);
 if(j>=42796){
  const n=s.l.reduce((t,[k])=>t+(k==="W"?1:0),0), m=s.r.reduce((t,[k])=>t+(k==="W"?1:0),0);
  if(j===42796){prevL=n;prevR=m;}
  const cls=z?z.ffour?"ffour":z.apacket?"ap":z.aodd?"ao":z.along?"al":s.l[1]?.[1]>=4n?"T":"s":String(s.q);
  if(n>prevL){
     hit("L",lRoute,lStart,j,n);lStart=j;lRoute="";prevL=n;
  }
  if(m>prevR){
     hit("R",rRoute,rStart,j,m);rStart=j;rRoute="";prevR=m;
  }
  if(j<=43500){
    const select=st=>st.slice(0,12).map(([k,v])=>[k,String(v)]);
    focus.push({call:j,mode:s.q,type:cls,L:select(s.l),R:select(s.r),left:n,right:m,clock:String(z?.ms??1n)});
  }
  lRoute+=cls;rRoute+=cls;
  if(j===42796||j%2500===0||j===43500)bigEvents.push([j,s.q,n,m,s.l.slice(0,3).map(([k,v])=>[k,String(v).length]),s.r.slice(0,3).map(([k,v])=>[k,String(v).length])]);
 }
 if(j===43500)break;
 T+=z?.ms??1n;
 s=y;
}
const winners=Object.entries(blocks).sort((a,b)=>b[1].count-a[1].count).slice(0,18);
console.log(JSON.stringify({winners,bigEvents,focus,kernelVerified:false}));
