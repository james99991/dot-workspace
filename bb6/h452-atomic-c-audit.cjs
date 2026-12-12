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
for(const [L,R] of [["111","0"],["111","11"],["111","1000"],["111","10010"],["111","1010"],["110","0"]]){
 const p=orderRoot(atGate(L,R)),cert=actualOrdered(p);A(cert);
 rows.push({L,R,root:p,excluded:cert});
}
for(const L of ["110","111"])for(const R of L==="110"?["11","1000","10010","10011","1010","1011"]:["10011","1011"]){
 const p=orderRoot(atGate(L,R)), depth=R==="10011"?4:3;
 let front=[p],leaves=[],tree=[];
 for(let i=0;i<depth;i++){
  const layer=[], next=[];
  for(const q of front){
   if(i===3&&q[0]===2&&q[1][0][1]==="0"){leaves.push({depth:i,q});continue;}
   const arc=orderParents(q).map(z=>{const c=actualOrdered(z,3000);if(!c)next.push(z);return {z,...(c?{excluded:c}:{live:true})};});
   layer.push({q,arc});
  }
  tree.push(layer);front=next;
 }
 leaves.push(...front.map(q=>({depth,q})));
 const exp=(L==="110"?1:0)+(R==="10011"||R==="1011"?1:0);
 A.equal(leaves.length,exp);
 rows.push({L,R,root:p,tree,leaves});
}
{
 const L="0011",R="00",root=orderRoot(atGate(L,R));
 let front=[root],tree=[];
 for(const [mode,read] of [[1,"1"],[0,"0"]]){
  const layer=[], next=[];
  for(const q of front){
   const arc=orderParents(q).map(z=>{
    if(z[0]===mode&&z[1][0][1]===read){next.push(z);return {z,live:true};}
    const c=actualOrdered(z);A(c);return {z,excluded:c};
   });
   layer.push({q,arc});
  }
  A.equal(next.length,1);tree.push(layer);front=next;
 }
 rows.push({L,R,root,tree,leaves:front.map(q=>({q,depth:2}))});
}
for(const r of rows){
 const ds=r.tree?.flatMap(l=>l.flatMap(p=>p.arc.filter(a=>a.excluded).map(a=>a.excluded.length)))??[r.excluded.length];
 console.error(JSON.stringify({L:r.L,R:r.R,branches:r.leaves?.map(x=>[x.depth,fmt(x.q)]),dead:ds.length,total:ds.reduce((a,b)=>a+b,0),max:Math.max(...ds)}));
}
if(process.argv[2]==="json")console.log(JSON.stringify(rows));

