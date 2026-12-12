"use strict";
const A=require("node:assert/strict");
const tab="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function literal(left,right,ticks){
 const s=new Set([...left].flatMap((b,i)=>b==="1"?[-i]:[]).concat([...right].flatMap((b,i)=>b==="1"?[i+1]:[])));
 let q=2,h=0,steps=[];
 for(let i=0;i<ticks;i++){
  const b=+s.has(h),op=tab[2*q+b];A.notEqual(op,"---");
  steps.push(String.fromCharCode(65+q)+b);
  if(op[0]==="1")s.add(h);else s.delete(h);
  h+=op[1]==="R"?1:-1;q=op.charCodeAt(2)-65;
 }
 const dump=(start,d)=>Array.from({length:Math.max(left.length,right.length)+ticks+2},(_,i)=>+s.has(h+start+d*i)).join("").replace(/0+$/,"");
 return {q,h,steps:steps.join(" "),L:dump(0,-1),R:dump(1,1)};
}
const P="1110110",W="1011001",trim=s=>s.replace(/0+$/,"");
let pairs=0;
for(let a=0;a<32;a++)for(let b=0;b<32;b++){
 const L=P+a.toString(2).padStart(5,"0"), R=b.toString(2).padStart(5,"0");
 const short=literal("00"+L,"00001"+R,6), long=literal(P+L,R,7);
 const left=trim(L),right=trim(W+R);
 A.deepEqual(short,{q:2,h:-2,steps:"C0 A0 B0 C1 D1 E0",L:left,R:right});
 A.deepEqual(long,{q:2,h:-7,steps:"C1 D1 E1 B0 C1 D1 E0",L:left,R:right});
 pairs++;
}
console.log(JSON.stringify({pairs,primitiveMoves:13*pairs}));
