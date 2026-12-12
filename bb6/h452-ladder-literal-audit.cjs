"use strict";
const A=require("node:assert/strict");
const {raw}=require("./h452-splice-literal.cjs");
const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const tails=Array.from({length:32},(_,i)=>i.toString(2).padStart(5,"0"));
let checks=0,steps=0;
for(let n=0;n<24;n++) for(const U of tails)for(const V of tails){
 const L="0"+"11000".repeat(n)+"10010"+U,R="0100"+V;
 const x=[...L].flatMap((b,i)=>b==="1"?[-1-i]:[]).concat([...R].flatMap((b,i)=>b==="1"?[i]:[]));
 const limit=18+15*n;
 const result=raw(2,x,limit+1);
 A(result.halted);A.equal(result.q,5);A.equal(result.t,limit);
 const tape=new Set(x);let q=2,h=0,prev="R",turns=0;
 for(let j=0;j<limit;j++){
  const op=table[2*q+Number(tape.has(h))];A.notEqual(op,"---");
  if(op[1]!==prev){turns++;prev=op[1];}
  if(op[0]==="1")tape.add(h);else tape.delete(h);
  h+=op[1]==="R"?1:-1;q=op.charCodeAt(2)-65;
 }
 A.equal(turns,5+4*n);
 checks++;steps+=limit;
}
console.log({checks,steps});
