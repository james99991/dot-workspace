"use strict";
const assert=require("node:assert/strict");
const {skipAPacket}=require("./h452-fast-counted.cjs");
const {step}=require("./h452-frontier-big.cjs");
const tm="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const O=n=>["O",BigInt(n)],Z=n=>["Z",BigInt(n)],W=n=>["W",BigInt(n)];
const p=({l,r})=>{
 const tape=new Set();
 const str=L=>L.map(([k,a])=>({O:"1",Z:"0",W:"011"})[k].repeat(Number(a))).join("");
 [...str(l)].forEach((b,j)=>{if(b==="1")tape.add(-1-j)});
 [...str(r)].forEach((b,j)=>{if(b==="1")tape.add(j)});
 return [...tape].sort((a,b)=>a-b);
};
function literal(s,count){
 const tape=new Set(p(s));let q=0,h=0;
 for(let t=0n;t<count;t++){
  const op=tm[2*q+Number(tape.has(h))];assert.notEqual(op,"---");
  if(op[0]==="1")tape.add(h);else tape.delete(h);
  h+=op[1]==="R"?1:-1; q=op[2].charCodeAt(0)-65;
 }
 return [q,[...tape].map(j=>j-h).sort((a,b)=>a-b)];
}
let samples=0;
for(const fuel of [4,6,10,14,20])for(const x of [2,8,14,26,48])for(const y of [0,2,6,24]){
 const s={q:0,l:[O(1),Z(1),W(2),O(2),W(1),Z(1),W(fuel),Z(2),W(3),O(2)],
   r:y?[W(x),O(2),W(y)]:[W(x)]};
 const goal=skipAPacket(s);
 if(!goal)continue;
 let a=s,k=0n;
 for(let i=0n;i<goal.ms;i++){
  a=step(a);assert(a);k+=a.k;
  assert(!(a.q===4&&a.l[0]?.[0]==="O"&&a.l[0][1]===3n));
 }
 assert.deepEqual([a.q,a.l,a.r,k],[goal.q,goal.l,goal.r,goal.k]);
 assert.deepEqual(literal(s,k),[goal.q,p(goal)]);
 samples++;
}
console.log("H452: checked "+samples+" prepared A batches against raw macro rules and the literal transition table");
