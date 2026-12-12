"use strict";
const A=require("node:assert/strict");
const {history,raw}=require("./h452-splice-literal.cjs");
const n=Number(process.argv[2]??9000),horizon=Number(process.argv[3]??300),cap=Number(process.argv[4]??3500);
const rows=history(n),seen=new Set(),m=Number(process.argv[5]??0);
const count=n=>m?n%m:n;
let rng=0x9fe0c192,tested=0;
function rnd(){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return rng>>>0;}
for(const k of [14,12,10,9,8,7,6,5,4,3,2,1,0]){
 const groups=new Map();
 for(const x of rows){
  const key=[x.q,count(x.l.length),count(x.r.length),x.L.slice(0,k).padEnd(k,"0"),x.R.slice(0,k).padEnd(k,"0")].join("/");
  if(!groups.has(key))groups.set(key,[]);
  groups.get(key).push(x);
 }
 let match=0;
 for(const g of groups.values()){
  if(g.length<2)continue;
  const T=g.length*g.length;
  for(let i=0;i<Math.min(T,cap);i++){
   const a=T<=cap?g[Math.floor(i/g.length)]:g[rnd()%g.length];
   const b=T<=cap?g[i%g.length]:g[rnd()%g.length];
   if(a.L===b.L||a.R===b.R)continue;
   const key=a.t*n+b.t;if(seen.has(key))continue;seen.add(key);tested++;
   const v=[...a.l,...b.r],p=raw(a.q,v,horizon);
   if(p.halted){
    match++;
    console.log(JSON.stringify({k,a:a.t,b:b.t,q:a.q,counts:[a.l.length,a.r.length,b.l.length,b.r.length],l:a.l,r:a.r,l2:b.l,r2:b.r,halt:p.t,stop:p.ones,tested}));
    if(match>=3)break;
   }
  }
  if(match>=3)break;
 }
 console.log(JSON.stringify({k,m,n,tested,match}));
 if(match)break;
}
