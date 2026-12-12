"use strict";
const A=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g).flatMap((op,i)=>op==="---"?[]:[{from:i>>1,read:String(i%2),to:op.charCodeAt(2)-65,d:op[1]==="R"?1:-1,w:op[0]}]);
const pat=(q,L,R,word)=>[q,L,R,word];
function atGate(l,r){const w=[...l].reverse().join("");return [2,1-w.length,r.length,w+r];}

function orderRoot([q,L,R,w]){return [q,[...w].flatMap((b,i)=>b==="?"?[]:[[i+L,b]])];}
function orderParents([q,ps]){
 return table.flatMap(h=>{
  if(h.to!==q||ps.some(([i,b])=>i===-h.d&&b!==h.w))return [];
  return [[h.from,[[0,h.read],...ps.filter(x=>x[0]!==-h.d).map(([i,b])=>[i+h.d,b])]]];
 });
}
const rows=[];
function actualOrdered(p,cap=30000){
 const repr=p=>JSON.stringify(p),seen=new Map([[repr(p),p]]);
 for(const [k,q] of seen){
  if(q[0]===0&&q[1].every(x=>x[1]==="0")||seen.size>cap)return null;
  for(const z of orderParents(q)){const k=repr(z);if(!seen.has(k))seen.set(k,z);}
 }
 return [...seen.values()];
}
function fmt([q,p]){const m=new Map(p),L=Math.min(...m.keys()),R=Math.max(...m.keys()),bits=Array.from({length:1+R-L},(_,k)=>m.get(k+L)??"?").join("");return ["ABCDEF"[q],bits.slice(0,1-L).split("").reverse().join(""),bits.slice(1-L)];}


for(const [L,R,expected] of [
 ["00110","0100",[[2,"00","0100100"],[2,"0010","10100"]]],
 ["00111","0100",[[2,"0011","10100"]]]
]){
 const root=orderRoot(atGate(L,R)),tree=[],leaves=[];
 function visit(q,d){
  const x=fmt(q);
  if(d&&expected.some(y=>JSON.stringify(y)===JSON.stringify([q[0],x[1],x[2]]))){
   leaves.push({q,depth:d,x:[q[0],x[1],x[2]]});return;
  }
  A(d<5,JSON.stringify({d,q,x}));
  const arc=orderParents(q).map(z=>{
   const live=expected.some(y=>JSON.stringify(y)===JSON.stringify([z[0],...fmt(z).slice(1)]));
   const c=live?null:actualOrdered(z,3000);
   if(c)return {z,excluded:c};
   visit(z,d+1);
   return {z,live:true};
  });
  (tree[d]??=[]).push({q,arc});
 }
 visit(root,0);
 A.equal(leaves.length,expected.length);
 rows.push({L,R,root,tree,leaves});
}
for(const [L,R] of [
 ["00110010","0100100"],["001100111","0100100"],
 ["001110010","0100100"],["0011100111","0100100"],
 ["00010","0100100"],["000111","0100100"]
]){
 const root=orderRoot(atGate(L,R)), excluded=actualOrdered(root,1000);A(excluded);
 rows.push({L,R,root,excluded});
}
console.log(JSON.stringify(rows));
