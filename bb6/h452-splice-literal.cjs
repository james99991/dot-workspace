"use strict";
const A=require("node:assert/strict");
const tab="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function raw(q,x,ticks){
 const ones=new Set(x);let head=0,t=0;
 for(;t<ticks;t++){
  const op=tab[2*q+Number(ones.has(head))];
  if(op==="---")break;
  if(op[0]==="1")ones.add(head);else ones.delete(head);
  head+=op[1]==="R"?1:-1;q=op.charCodeAt(2)-65;
 }
 return {q,t,halted:tab[2*q+Number(ones.has(head))]==="---",
  ones:[...ones].map(i=>i-head).sort((a,b)=>a-b)};
}
function history(n){
 let q=0,h=0;const ones=new Set(),out=[];
 for(let t=0;t<n;t++){
  const l=[],r=[];for(const i of ones)(i<h?l:r).push(i-h);
  const a=Math.max(0,...l.map(i=>-i)),b=Math.max(-1,...r);
  let L="",R="";
  for(let i=1;i<=a;i++)L+=Number(ones.has(h-i));
  for(let i=0;i<=b;i++)R+=Number(ones.has(h+i));
  out.push({t,q,L,R,l:l.sort((a,b)=>a-b),r:r.sort((a,b)=>a-b)});
  const op=tab[2*q+Number(ones.has(h))];A(op!=="---");
  if(op[0]==="1")ones.add(h);else ones.delete(h);
  q=op.charCodeAt(2)-65;h+=op[1]==="R"?1:-1;
 }
 return out;
}
module.exports={raw,history};
