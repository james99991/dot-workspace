"use strict";
// Independent primitive execution: not using the accelerated/word-stack model.
const A=require("node:assert/strict");
const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA";
const prog=table.split("_").map(row=>[row.slice(0,3),row.slice(3)]);
const expand=words=>words.map(([tag,w])=>({O:"1",Z:"0",W:"011"})[tag].repeat(w)).join("");
const left=[["O",3],["W",1],["O",2],["W",1],["Z",1],["W",1],["O",1]];
const right=[["Z",1],["W",21],["O",2],["W",2],["O",2],["W",40]];
function execute(mode,L,R,initial,cap){
 const S=new Set();
 [...expand(L)].forEach((b,i)=>{if(b==="1")S.add(-1-i);});
 [...expand(R)].forEach((b,i)=>{if(b==="1")S.add(i);});
 let head=initial,q=mode;
 for(let executed=0;executed<cap;executed++){
  const bit=Number(S.has(head)),ins=prog[q.charCodeAt(0)-65][bit];
  if(ins==="---")return {executed,q,head,bit};
  if(ins[0]==="1")S.add(head);else S.delete(head);
  head+=ins[1]==="R"?1:-1;q=ins[2];
 }
 return null;
}
const preparation=execute("F",left,right,-1,12000);
A.deepEqual(preparation,{executed:11240,q:"F",head:-17,bit:0});
const payingRight=right.map((t,i)=>i===3?["W",10]:t);
const paying=execute("F",left,payingRight,-1,32000);
A.deepEqual(paying,{executed:31060,q:"F",head:-17,bit:0});
const exposed=execute("C",[["W",1],["O",1]],[["O",1],["W",3],["O",2],["W",18],["O",2],["W",58]],-1,20);
A.equal(exposed?.executed,6);
console.log(JSON.stringify({exactTable:table,preparedNotBlank:true,preparation,paying,exposed}));
