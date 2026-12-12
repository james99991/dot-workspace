"use strict";
const A=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g).flatMap((op,i)=>op==="---"?[]:[{from:i>>1,read:String(i%2),to:op.charCodeAt(2)-65,d:op[1]==="R"?1:-1,w:op[0]}]);
function atGate(l,r){const w=[...l].reverse().join("");return [2,1-w.length,r.length,w+r];}

function orderRoot([q,L,R,w]){return [q,[...w].flatMap((b,i)=>b==="?"?[]:[[i+L,b]])];}
function orderParents([q,ps]){
 return table.flatMap(h=>{
  if(h.to!==q||ps.some(([i,b])=>i===-h.d&&b!==h.w))return [];
  return [[h.from,[[0,h.read],...ps.filter(x=>x[0]!==-h.d).map(([i,b])=>[i+h.d,b])]]];
 });
}
function orderClosed(p,cap=30000){
 const repr=p=>JSON.stringify(p), root=orderRoot(p), seen=new Map([[repr(root),root]]);
 for(const [k,q] of seen){
  if(q[0]===0&&q[1].every(x=>x[1]==="0")||seen.size>cap)return null;
  for(const z of orderParents(q)){
    const k=repr(z);if(!seen.has(k))seen.set(k,z);
  }
 }
 return [...seen.values()];
}

function normal([q,ps]){
 const l=Math.min(...ps.map(x=>x[0])),r=Math.max(...ps.map(x=>x[0])),m=new Map(ps);
 return [q,l,r,Array.from({length:1+r-l},(_,j)=>m.get(l+j)??"?").join("")];
}
function orderExact(p,cap=30000){
 const repr=p=>JSON.stringify(p), seen=new Map([[repr(p),p]]);
 for(const [k,q] of seen){
  if(q[0]===0&&q[1].every(x=>x[1]==="0")||seen.size>cap)return null;
  for(const z of orderParents(q)){const k=repr(z);if(!seen.has(k))seen.set(k,z);}
 }
 return [...seen.values()];
}

function fmt([q,p]){
 const m=new Map(p),lo=Math.min(...m.keys()),hi=Math.max(...m.keys());
 return [q,Array.from({length:1-lo},(_,j)=>m.get(-j)??"?").join(""),Array.from({length:hi},(_,j)=>m.get(j+1)??"?").join("")];
}
const out=[];
for(const [name,L,R,bound] of [["run","110111","11",5]]){
 const init=atGate(L,R);init[0]=0;
 const root=orderRoot(init),tree=[],leaves=[];
 function visit(q,d){
  if(d>0&&(q[0]===0&&q[1][0][1]==="1"||d===bound)){
   leaves.push({q,depth:d,x:fmt(q)});return;
  }
  const arc=orderParents(q).map(z=>{
   const cert=orderExact(z,500);
   if(cert)return {z,excluded:cert};
   visit(z,d+1);
   return {z,live:true};
  });
  A(arc.length>0,JSON.stringify({name,d,q}));
  (tree[d]??=[]).push({q,arc});
 }
 visit(root,0);
 console.error(name,JSON.stringify(leaves.map(({depth,x})=>[depth,x])));
 out.push({name,mode:0,L,R,root,tree,leaves});
}
console.log(JSON.stringify(out));