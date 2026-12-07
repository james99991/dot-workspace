"use strict";
// Independent bounded validation of the one-step right-key invariant, not a
// blank-tape proof. Uses actual run lengths, not Lean's stored count fields.
const assert=require("node:assert/strict");
const {step,start}=require("./h452-frontier.cjs");
const is=(s,i,t,n)=>s[i]?.[0]===t&&(n===undefined||s[i]?.[1]===n);
const key=(r,i)=>is(r,i,"W")&&is(r,i+1,"O",1);
const keyCount=r=>r.reduce((n,_,i)=>n+Number(key(r,i)),0);
function scope(s){
 const {q,l,r}=s,k=keyCount(r);
 return !k||k===1&&(q===5&&is(l,0,"O",1)&&is(r,0,"W",1)&&key(r,0)||
                     q===1&&is(r,0,"O",1)&&is(r,1,"W",1)&&key(r,1));
}
const canon=r=>!(r.at(-1)?.[0]==="Z")&&
 r.every(([t],i)=>t!==r[i+1]?.[0]&&!(t==="Z"&&is(r,i+1,"O")&&r[i+1][1]>=2));
const tokens=["O","Z","W"].flatMap(t=>[1,2,3,4].map(n=>[t,n]));
const rights=[[]];
function gen(r){
 if(r.length===4) return;
 for(const x of tokens){
  if(x[0]===r.at(-1)?.[0]||r.at(-1)?.[0]==="Z"&&x[0]==="O"&&x[1]>1)continue;
  const rr=[...r,x];
  if(canon(rr))rights.push(rr);
  gen(rr);
 }
}
gen([]);
rights.push([["O",1],["Z",1],["W",1],["Z",1],["W",1],["Z",1],["W",2]]);
const lefts=[[],[["O",1]],[["O",2]],[["O",3]],[["O",4]],[["Z",1],["W",1]],[["Z",2],["O",1]],
 [["W",1]],[["W",2],["O",1]],[["O",1],["Z",1],["W",1]],[["O",1],["Z",2],["W",1]],
 [["O",1],["W",1]],[["O",1],["W",2]],[["O",3],["W",1]]];
let checked=0,newF=0,fToB=0,bConsumes=0;
assert(scope(start()));
for(const q of [0,1,2,4,5])for(const l of lefts)for(const r of rights){
 if((q===0||q===5)&&!is(l,0,"O",1)&&!is(l,0,"O",3))continue;
 if(q===2&&(is(l,0,"O")&&l[0][1]>=3||is(r,0,"O",2)))continue;
 if(q===0&&is(l,0,"O",3)&&is(r,0,"O",4))continue;
 if(q===4&&!is(r,0,"W"))continue;
 if(q===5&&is(r,0,"O"))continue;
 const s={q,l,r};
 if(!scope(s))continue;
 const u=step(s);
 if(!u)continue;
 assert(scope(u),JSON.stringify({s,u}));
 checked++;
 if(!keyCount(r)&&keyCount(u.r))newF++;
 if(q===5&&keyCount(r)&&u.q===1)fToB++;
 if(q===1&&keyCount(r)&&!keyCount(u.r))bConsumes++;
}
assert(checked&&newF&&fToB&&bConsumes);
console.log(JSON.stringify({rights:rights.length,checked,newF,fToB,bConsumes}));
