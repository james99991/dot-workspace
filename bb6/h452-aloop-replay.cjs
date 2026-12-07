"use strict";
const assert=require("node:assert/strict");
const {skipAPacket,skipAOdd,skipALong}=require("./h452-fast-counted.cjs");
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
 const tape=new Set(p(s));let q=s.q,h=0;
 for(let t=0n;t<count;t++){
  const op=tm[2*q+Number(tape.has(h))];assert.notEqual(op,"---");
  if(op[0]==="1")tape.add(h);else tape.delete(h);
  h+=op[1]==="R"?1:-1; q=op[2].charCodeAt(0)-65;
 }
 return [q,[...tape].map(j=>j-h).sort((a,b)=>a-b)];
}
function check(s,goal){
 if(!goal)return false;
 let a=s,k=0n;
 for(let i=0n;i<goal.ms;i++){
  a=step(a);assert(a);k+=a.k;
  assert(!(a.q===4&&a.l[0]?.[0]==="O"&&a.l[0][1]===3n));
 }
 assert.deepEqual([a.q,a.l,a.r,k],[goal.q,goal.l,goal.r,goal.k]);
 assert.deepEqual(literal(s,k),[goal.q,p(goal)]);
 return true;
}
let samples=0, odd=0;
for(const fuel of [4,6,10,14,20])for(const x of [2,8,14,26,48])for(const y of [0,2,6,24]){
 const s={q:0,l:[O(1),Z(1),W(2),O(2),W(1),Z(1),W(fuel),Z(2),W(3),O(2)],
   r:y?[W(x),O(2),W(y)]:[W(x)]};
 samples+=+check(s,skipAPacket(s));
}
for(const fuel of [1,3,7,21,49])for(const w of [2,4,18,40,104])for(const tail of [[],[Z(1),W(1),Z(1),W(17),O(2)]]){
 const s={q:0,l:[O(1),W(3),O(2),W(1),Z(1),W(fuel),...tail],r:[O(2),W(w)]};
 odd+=+check(s,skipAOdd(s));
}
console.log("H452: checked "+samples+" even-fuel and "+odd+" odd-fuel A batches against raw macro rules and the literal transition table");
let long=0;
for(const m of [3,4,5])for(const fuel of [4,6,10])for(const bump of [0,2,20]){
 const words=Array.from({length:m},(_,j)=>j===m-1?2+bump:6*4**j+4+bump);
 const s={q:0,l:[O(1),Z(1),W(2),O(2),W(1),Z(1),W(fuel),Z(1),W(3),O(2)],
   r:[W(words[0]),...words.slice(1).flatMap(w=>[O(2),W(w)])]};
 long+=+check(s,skipALong(s));
}
console.log("H452: checked "+long+" arbitrary-depth A batches on literal tapes");
let peels=0;
for(const old of [[16,2],[64,2],[96,28,2]])for(const depth of [1,2]){
 const tail=[Z(2),W(5),O(2)], newWords=[14,18].slice(0,depth);
 let p0=12,q0=17,r=old.slice(),total=0;
 const mk=(p,q,ws,r)=>({q:1,l:[O(3),W(1),Z(1),W(p),O(1),W(q),
   ...ws.flatMap(w=>[Z(2),W(w)]),...tail],r:[O(1),Z(1),O(1),W(r[0]),...r.slice(1).flatMap(w=>[O(2),W(w)])]});
 const s=mk(p0,q0,newWords,r);
 let ok=true;
 for(const next of newWords){
  const n=r.length;
  if(r.some((v,j)=>j<n-1&&v<6*4**j+2)){ok=false;break;}
  r=[p0,...r.map((v,j)=>v+(j===n-1?1:-1)*6*4**j)];
  p0=q0-1;q0=next-1;total+=108*4**(n-1)-1;
 }
 if(!ok)continue;
 const goal=mk(p0,q0,[],r);
 let a=s,k=0n;
 for(let j=0;j<total;j++){a=step(a);assert(a);k+=a.k;assert(!(a.q===4&&a.l[0][0]==="O"&&a.l[0][1]===3n));}
 assert.deepEqual([a.q,a.l,a.r],[goal.q,goal.l,goal.r]);
 assert.deepEqual(literal(s,k),[goal.q,p(goal)]);peels++;
}
console.log("H452: checked "+peels+" prepared left-to-right peel plans against the literal machine");
