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
const reports=[];
for(const [id,L,seq] of [
 ["AA","001101110",[[1,"1"],[0,"0"],[2,"0"],[1,"1"],[0,"0"],[5,"1"],[0,"1"],[2,"0"]]],
 ["BAorB-G3","0010111",[[1,"1"],[0,"0"],[5,"1"]]]
]){
 let p=orderRoot(atGate(L,"1010"));const rows=[];
 for(const [i,[q,b]] of seq.entries()){
  const parents=orderParents(p),keep=parents.filter(z=>z[0]===q&&z[1][0][1]===b);
  A.equal(keep.length,1);const next=keep[0];
  const arcs=parents.filter(z=>z!==next).map(z=>{
   const cert=orderExact(z,2000);
   if(cert)return {z,cert};
   A(id==="AA"&&i===2&&z[0]===5);
   return {z,alternatingF:true};
  });
  rows.push({p,next,arcs});p=next;
 }
 reports.push({id,rows,last:normal(p)});
}
const dead=[
 ["FirstAA",2,"00101110","1101"],
 ["FirstBA",2,"000111","1101"],
 ["LoopOne",2,"01","110100100"],
 ["LoopMany",2,"01","110101"],
 ["EndA",0,"1111","100100"],
].map(([id,q,L,R])=>{
 const p=atGate(L,R);p[0]=q;
 const cert=orderClosed(p);A(cert);
 return {id,q,L,R,cert};
});
for(const r of reports)
 console.error(JSON.stringify({id:r.id,last:r.last,arcs:r.rows.map(x=>x.arcs.map(y=>y.cert?.length??"alternatingF"))}));
console.error(JSON.stringify(dead.map(x=>[x.id,x.cert.length])));
if(process.argv[2]==="json")console.log(JSON.stringify({reports,dead}));
