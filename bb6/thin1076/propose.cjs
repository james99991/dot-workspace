"use strict";
// Candidate endpoint only. The proof checker independently certifies every step.
const fs=require("node:fs"),A=require("node:assert/strict");
const {step}=require("../h452-frontier-big.cjs"),{skipCountOnly:skip}=require("../h452-fast-counted.cjs");
const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),i=BigInt(seed.i), L=xs=>xs.map(([k,v])=>[k,BigInt(v)]);
let s={q:seed.s.q,l:L(seed.s.l),r:L(seed.s.r)}, t=0n;
const N=s.r[2][1],w=s.l.filter(([k])=>k==="W").map(([,v])=>v), head=N/4n+(1039n*N/8n-775823n)/3n;
const conf=({q,l,r})=>({q,l,r}),O=v=>["O",v],W=v=>["W",v],Z=v=>["Z",v];
const make=(xs,N)=>({q:4,l:[O(3n),...xs.flatMap((v,i)=>i===xs.length-1?[W(v)]:[W(v),Z(2n)]),O(2n)],r:[W(2n),O(2n),W(N),O(2n),W(10n)]});
A.equal(N,2n**1076n);A.equal(w.length,537);A.deepEqual(s,make(w,N));
for(let k=0;k<369464;k++){const a=skip(s)??step(s);A(a);s=a;t+=a.ms??1n;}
A.equal(t,29988n*N+84n*BigInt(w.length)+137250930n);
const v=[2303n*4n*N/8n+4824759n,...w.map((x,j)=>j===0?x+2n-head:j===w.length-1?x:x-7n*(N/4n**BigInt(j+1))/2n)];
A.deepEqual(conf(s),make(v,4n*N));
console.log(JSON.stringify(seed));
console.log(JSON.stringify({i:i+t,s:conf(s)},(_,v)=>typeof v==="bigint"?String(v):v));
