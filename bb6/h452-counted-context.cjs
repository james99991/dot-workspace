"use strict";
// Two-sided NGramCPS with the exact independent counts of the ones on
// each half tape, modulo m. F0 in this abstraction is not a verdict.
const A=require("node:assert/strict");
const code="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA";
const tab=code.replaceAll("_","").match(/.{3}/g);
function search(k,m,limit=4000000,hist=1){
 const mod=m;
 m=mod*hist;
 const residue=(v,x,adj)=>((Math.floor(v/hist)+mod+x)%mod)*hist+(v%hist+hist+adj)%hist;
 const bits=2**k,mask=bits-1,high=bits/2;
 const facts=[new Uint8Array(bits*m),new Uint8Array(bits*m)];
 const watch=[new Map(),new Map()];
 const nodes=[],seen=new Map(),orig=new Map();
 let freq=0;
 const num=(q,l,r,ml,mr)=>((((q*bits+l)*bits+r)*m+ml)*m+mr);
 const bitsText=n=>n.toString(2).padStart(k,"0");
 const first=n=>Number(n>=high),second=n=>Number(Boolean(n&(high>>1)));
 const repr=x=>[String.fromCharCode(65+x[0]),bitsText(x[1]),bitsText(x[2]),x[3],x[4]];
 function fact(side,key,b,by){
  if(facts[side][key]&(1<<b))return;
  freq++;facts[side][key]|=1<<b;orig.set(`${side}:${key}:${b}`,by);
  for(const a of watch[side].get(key)??[])apply(a,b,by);
 }
 function apply(w,b,by){
  if(w>=0){extend(w,b,by);return;}
  const i=-w-1,[q,,r,,mr]=nodes[i],read=Number(r>=high),op=tab[2*q+read];
  const written=Number(op[0]),changed=written*high+(r%high);
  fact(1,changed*m+residue(mr,written-read,(written-read)*second(r)),b,i);
 }
 function addWatch(side,key,w){
  const already=facts[side][key];
  if(!watch[side].has(key))watch[side].set(key,[]);
  watch[side].get(key).push(w);
  for(let b=0;b<2;b++)if(already&(1<<b))apply(w,b,orig.get(`${side}:${key}:${b}`));
 }
 function push(q,l,r,ml,mr,parent,by){
  const n=num(q,l,r,ml,mr);
  if(seen.has(n))return;
  if(nodes.length>=limit)throw Error("state cap");
  seen.set(n,nodes.length);nodes.push([q,l,r,ml,mr,parent,by]);
 }
 function extend(id,b,by){
  const [q,l,r,ml,mr]=nodes[id],read=r>=high?1:0,op=tab[2*q+read];
  const w=Number(op[0]),p=op.charCodeAt(2)-65;
  if(op[1]==="R")push(p,w*high+(l>>1),((r<<1)&mask)+b,residue(ml,w,w*first(l)),residue(mr,-read,-read*second(r)),id,by);
  else push(p,((l<<1)&mask)+b,(l>=high?high:0)+(w*(high/2)|0)+(r%high>>1),residue(ml,-first(l),-first(l)*second(l)),residue(mr,w-read+first(l),(w-read)*second(r)+first(l)*w),id,by);
 }
 fact(0,0,0,-1);fact(1,0,0,-1);
 push(0,0,0,0,0,-1,-1);
 try{
 for(let i=0;i<nodes.length;i++){
  const [q,l,r,ml,mr]=nodes[i],read=Number(r>=high),op=tab[2*q+read];
  if(op==="---"){
   const trace=[];
   for(let p=i;p>=0;p=nodes[p][5]){
    const x=nodes[p];trace.push({x:repr(x),via:x[6]<0?null:repr(nodes[x[6]]),id:p});
   }
   return {k,m:mod,hist,closed:false,halt:i,states:nodes.length,facts:freq,trace:trace.reverse()};
  }
  const w=Number(op[0]);
  let side,key;
  if(op[1]==="R"){
   fact(0,(w*high+(l>>1))*m+residue(ml,w,w*first(l)),l&1,i);
   side=1;key=r*m+mr;
  }else{
   const first=Number(l>=high),changed=w*high+(r%high);
   const v=first*high+(changed>>1);
   fact(1,v*m+residue(mr,w-read+first,(w-read)*second(r)+first*w),changed&1,i);
   // R after writing is also a suffix of the new R stack.
   // Its first k bits are known, but its kth successor was the
   // same as before writing; transport those dictionary entries.
   addWatch(1,r*m+mr,-i-1);
   side=0;key=l*m+ml;
  }
  addWatch(side,key,i);
 }
 }catch(e){if(e.message!=="state cap")throw e;return {k,m:mod,hist,closed:false,error:e.message,states:nodes.length,facts:freq};}
 return {k,m:mod,hist,closed:true,states:nodes.length,facts:freq};
}
if(require.main===module){
 for(const k of (process.argv[2]??"2,3,4,5,6,7,8,9,10").split(",").map(Number)){
  A(k>=2&&k<=20);
  for(const m of (process.argv[3]??"1,2,3,4").split(",").map(Number)){
   const r=search(k,m,Number(process.argv[4]??4000000),Number(process.argv[5]??1));
   console.log(JSON.stringify({...r,trace:r.trace?.slice(-5),abstractPath:r.trace?.length}));
  }
 }
}
module.exports={search};
