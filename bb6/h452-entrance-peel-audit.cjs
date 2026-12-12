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
const P="1110110";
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
for(const R of ["1010000","101010010"]){
 const z=atGate("010110"+P,R);z[0]=0;
 let front=[orderRoot(z)],history=[];
 for(let i=0;i<11;i++){
  const next=[];const rows=[];
  for(const p of front){
   const ps=orderParents(p),row={p,arcs:[]};
   for(const q of ps){
    const c=orderExact(q,2000);
    row.arcs.push({q,...(c?{dead:c}:{live:true})});
    if(!c)next.push(q);
   }
   rows.push(row);
  }
  A.equal(next.length,2);
  history.push(rows);front=next;
 }
 const certs=history.flatMap(r=>r.flatMap(x=>x.arcs.filter(a=>a.dead).map(a=>a.dead)));
 const last=front.map(normal);reports.push({R,history,last});
 console.error(JSON.stringify({R,last,dead:certs.length,total:certs.reduce((s,x)=>s+x.length,0),max:Math.max(...certs.map(x=>x.length))}));
}
if(process.argv[2]==="json")console.log(JSON.stringify(reports));

const more=[];
for(const L of ["1110010","11100111"])for(const R of ["1010000","101010010"]){
 const u=atGate("010110"+L,R);u[0]=0;
 const cert=orderExact(orderRoot(u),30000);A(cert);
 const row={L,R,cert};more.push(row);
 console.error(JSON.stringify({L,R,base:cert.length}));
}
if(process.argv[2]==="json")console.log(JSON.stringify({threeLeadingBases:more}));

