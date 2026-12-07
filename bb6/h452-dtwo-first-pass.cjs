"use strict";
const assert=require("node:assert/strict");
const path="./";
const {step}=require(path+"h452-frontier-big.cjs"),{skip}=require(path+"h452-fast-counted.cjs");
const W=x=>["W",x],O=x=>["O",x],Z=x=>["Z",x];
const left=(lead,a)=>[...lead,W(a[0]),...a.slice(1).flatMap(w=>[Z(2n),W(w)]),O(2n)];
function run(S,limit){
 let s=S,i=0n,k=0n;
 while(i<limit){
  const j=skip(s,limit-i);
  if(j&&i+j.ms<=limit){s=j;i+=j.ms;k+=j.k;continue;}
  s=step(s);assert(s);k+=s.k;i++;
 }
 return {...s,clock:k};
}
const tm="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function tape(s){
 const bits=L=>L.map(([k,a])=>({O:"1",Z:"0",W:"011"})[k].repeat(Number(a))).join("");
 const out=new Set(),sep=+(s.q<=1);
 [...bits(s.l)].forEach((v,j)=>{if(v==="1")out.add(-j-sep)});
 [...bits(s.r)].forEach((v,j)=>{if(v==="1")out.add(j+1-sep)});
 return out;
}
function literal(s,count){
 const T=tape(s);let q=s.q,h=0;
 for(let j=0;j<count;j++){
  const op=tm[2*q+Number(T.has(h))];assert.notEqual(op,"---");
  if(op[0]==="1")T.add(h);else T.delete(h);
  h+=op[1]==="R"?1:-1; q=op[2].charCodeAt(0)-65;
 }
 return [q,[...T].map(v=>v-h).sort((a,b)=>a-b)];
}
let tests=0;
for(const h of [3,4,5,6,7,8,9,10,14,24])for(const offset of [0n,2n,128n]){
 const N=4n**BigInt(h+1);
 const D=j=>N/4n**BigInt(j+1);
 const ws=[D(0)+1n+offset,...Array.from({length:h-2},(_,j)=>D(j+1)+2n+2n*offset*BigInt(j+1)),2n];
 const S={q:4,l:left([O(3n)],ws),r:[W(2n),O(2n),W(N),O(2n),W(10n)]};
 const t=run(S,18n*N+6n*BigInt(h)+20n);
 const first=[N+10n,3n*N/4n,...ws.map((w,j)=>j===h-1?w:w-D(j)/4n+(j===0?3n:0n))];
 assert.deepEqual([t.q,t.l,t.r],[1,left([],first),[O(1n)]]);
 if(h===3&&offset===0n){
  assert(Number.isSafeInteger(Number(t.clock)));
  assert.deepEqual(literal(S,Number(t.clock)),[t.q,[...tape(t)].sort((a,b)=>a-b)]);
 }
 const second=run(S,90n*N+12n*BigInt(h)+86n);
 const secondWidth=[4n*N+2n,10n,N/2n,...ws.map((w,j)=>j===h-1?w:w-D(j)/2n+(j===0?3n:0n))];
 assert.deepEqual([second.q,second.l,second.r],[1,left([],secondWidth),[O(1n)]]);
 const u=run(S,450n*N+24n*BigInt(h)+4438n);
 const last=ws.map((w,j)=>j===h-1?w:w-D(j)+(j===0?2n:0n));
 assert.deepEqual([u.q,u.l,u.r],[4,left([O(3n)],last),[W(2n),O(2n),W(2n*N-26n),O(2n),W(98n),O(2n),W(16n*N-30n),O(2n),W(130n)]]);
 tests++;
}
console.log("H452: two closed-form passes and full D2-to-D4 arc checked on "+tests+" prepared tapes, including tight guards and up to 24 left words");
