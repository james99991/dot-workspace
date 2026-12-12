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

const root=orderRoot(atGate("101101110110","0111"));
let front=[root],history=[];
for(let j=0;j<7;j++){
 let next=[], layer=[];
 for(const p of front){
  if(j===5&&p[0]===0)continue;
  const arcs=orderParents(p).map(q=>{
    const vals=new Map([[JSON.stringify(q),q]]);
    for(const z of vals.values()){
      if(vals.size>1500||(z[0]===0&&z[1].every(x=>x[1]==="0"))){next.push(q);return {q,live:true};}
      for(const v of orderParents(z))if(!vals.has(JSON.stringify(v)))vals.set(JSON.stringify(v),v);
    }
    return {q,dead:[...vals.values()]};
  });
  layer.push({p,arcs});
 }
 history.push(layer);front=next;
}
console.log(JSON.stringify([{R:"0111",history}]));
