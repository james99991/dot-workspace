"use strict";
const assert=require("node:assert/strict");
const {step}=require('./h452-frontier.cjs');
const t=(xs,i,a,n)=>xs[i]?.[0]===a&&(n===undefined||xs[i]?.[1]===n);
const base=(L,i)=>t(L,i,"W",1)&&t(L,i+1,"Z",1)&&t(L,i+2,"W");
const key=(L,i)=>t(L,i,"O")&&L[i][1]%2===1&&base(L,i+1);
const keyn=S=>S.reduce((n,_,i)=>n+Number(key(S,i)),0);
const bpair=R=>t(R,0,"O",1)&&t(R,1,"Z",1)&&t(R,2,"O",1);
const fpair=R=>t(R,0,"Z",1)&&t(R,1,"O",1);
const scope=({q,l,r})=>{
 const k=keyn(l);
 if(k===0)return true;
 if(k!==1)return false;
 if(q===1)return key(l,0)&&(bpair(r)||t(r,0,"O",1)&&t(r,1,"W"));
 if(q===0||q===5) {
  if(key(l,0))return true;
  return t(l,0,"O",1)&&(t(l,1,"W",1)||t(l,1,"Z",1))&&key(l,2)&&(q===5||t(r,0,"O",1));
 }
 return false;
};
const canonical=(l)=>!(l.at(-1)?.[0]==="Z")&&l.every(([t,d],i)=>i===0||t!==l[i-1][0]&&!(t==="O"&&d>=2&&l[i-1][0]==="Z"));
const tokens=["O","Z","W"].flatMap(t=>[1,2,3,4].map(n=>[t,n]));
const L=[[]], R=[[]];
function gen(r,ar,depth) {
 if(r.length===depth)return;
 for(const x of tokens){
  if(x[0]===r.at(-1)?.[0]||r.at(-1)?.[0]==="Z"&&x[0]==="O"&&x[1]>1)continue;
  const rr=[...r,x];
  if(canonical(rr))ar.push(rr);
  gen(rr,ar,depth);
 }
}
gen([],L,4);gen([],R,3);
const keys=[[["W",1],["Z",1],["W",1]], [["W",1],["Z",1],["W",2],["O",1]]];
for(const prefix of [...L])for(const x of keys){
 const l=[...prefix,...x];
 if(canonical(l))L.push(l);
}
R.push([["O",1],["Z",1],["O",1],["Z",1],["W",1]]);
const newUnpaired=(s,u)=>s.q===5&&t(s.l,0,"O",1)&&!fpair(s.r)&&!t(s.r,0,"W")&&keyn(s.l)===0&&keyn(u.l)>0;
const shape=L=>t(L,0,"O",1)&&(
   t(L,1,"Z",1)&&base(L,2)||
   t(L,1,"W",2)&&t(L,2,"Z",1)&&t(L,3,"W")||
   t(L,1,"W",1)&&t(L,2,"O")&&L[2][1]%2===0&&base(L,3));
let exclusions=0;
const counts={}, first={};
let checked=0;
for(let q of [0,1,2,4,5])for(let l of L)for(let r of R){
 if((q===0||q===5)&&!t(l,0,"O",1)&&!t(l,0,"O",3))continue;
 if(q===2&&(t(l,0,"Z")||t(l,0,"O")&&l[0][1]>=3||!t(r,0,"O")))continue;
 if(q===1&&(t(r,0,"Z")||t(l,0,"O")&&t(r,0,"O")&&r[0][1]>=2))continue;
 if(q===4&&!t(r,0,"W"))continue;
 if(q===5&&t(r,0,"O"))continue;
 const s={q,l,r};if(!scope(s))continue;
 const u=step(s);if(!u)continue;
 if(newUnpaired(s,u)){assert(shape(s.l),JSON.stringify({s,u}));exclusions++;continue;}
 checked++;
 if(scope(u))continue;
 const k=["ABCDEF"[q],l.slice(0,4).map(([a,b])=>a+Math.min(b,4)).join(""),r.slice(0,3).map(([a,b])=>a+Math.min(b,3)).join(""),"ABCDEF"[u.q],u.l.slice(0,4).map(([a,b])=>a+Math.min(b,4)).join("")].join("/");
 counts[k]=(counts[k]??0)+1;first[k]??={s,u};
}
assert(checked>2e6 && exclusions>0);
assert.deepEqual(counts,{},JSON.stringify(first));
console.log(JSON.stringify({checked,exclusions}));
