"use strict";
// Independent counted-macro and literal-table checks of both new
// post-bypass connectors, from prepared tapes only.
const assert=require("node:assert/strict");
const {step}=require("./h452-frontier-big.cjs");
const W=x=>["W",BigInt(x)],O=x=>["O",BigInt(x)],Z=x=>["Z",BigInt(x)];
const machine="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function tape(s){
 const out=new Set(),offset=+(s.q<=1);
 const bits=side=>side.map(([k,a])=>({O:"1",Z:"0",W:"011"})[k].repeat(Number(a))).join("");
 [...bits(s.l)].forEach((v,j)=>{if(v==="1")out.add(-j-offset);});
 [...bits(s.r)].forEach((v,j)=>{if(v==="1")out.add(j+1-offset);});
 return out;
}
const sorted=xs=>[...xs].sort((a,b)=>a-b);
function literal(s,count){
 const T=tape(s);let q=s.q,head=0;
 for(let i=0n;i<count;i++){
  const op=machine[2*q+Number(T.has(head))];
  assert.notEqual(op,"---");
  if(op[0]==="1")T.add(head);else T.delete(head);
  head+=op[1]==="R"?1:-1;
  q=op[2].charCodeAt(0)-65;
 }
 return [q,sorted([...T].map(v=>v-head))];
}
function check(s,n,want){
 let out=s,clock=0n;
 for(let i=0;i<n;i++){out=step(out);assert(out);clock+=out.k;}
 assert.deepEqual([out.q,out.l,out.r],[want.q,want.l,want.r]);
 assert.deepEqual(literal(s,clock),[want.q,sorted(tape(want))]);
}
let checks=0;
for(const a of [1,2,17,26])for(const d of [2,3,13])for(const n of [0,1,2,5,12]){
 const ws=Array.from({length:n},(_,i)=>6+7*i);
 const L=[Z(1),W(5),O(2)],R=[O(2),W(14),O(2),W(3)];
 const s={q:1,l:[O(2),W(a),...ws.flatMap(w=>[Z(1),W(1),Z(1),W(w)]),...L],r:[W(d),...R]};
 let left=a,head=d;const tail=[];
 for(const c of ws){tail.unshift(O(2),W(head-1));head=left+1;left=c+1;}
 check(s,11*n,{q:1,l:[O(2),W(left),...L],r:[W(head),...tail,...R]});
 checks++;
}
for(const a of [1,3,11,101])for(const c of [1,2,19])for(const d of [2,3,13]){
 const L=[Z(2),W(8),O(2)],R=[O(2),W(14),O(2),W(3)];
 check({q:1,l:[O(2),W(a),O(2),W(c),...L],r:[W(d),...R]},7,
  {q:1,l:[O(3),W(a),Z(1),W(c),...L],r:[O(1),Z(1),O(1),W(d-1),...R]});
 checks++;
}
console.log("H452: checked the staged unwind and O2 turn on "+checks+" literal prepared tapes");
