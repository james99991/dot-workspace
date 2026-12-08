"use strict";
const fs=require("node:fs"),A=require("node:assert/strict"),root=__dirname;
const {step}=require(root+"/h452-frontier-big.cjs"),{skipCountOnly:skip}=require(root+"/h452-fast-counted.cjs");
const src=JSON.parse(fs.readFileSync(process.argv[2],"utf8")), L=a=>a.map(([k,v])=>[k,BigInt(v)]);
let s={q:src.s.q,l:L(src.s.l),r:L(src.s.r)},t=0n;
const odd=s.r.filter(x=>x[0]==="W").map(x=>x[1]-1n),n=odd.length,a=s.l[3][1]-1n;
A.deepEqual(s.l,[["O",3n],["W",1n],["Z",1n],["W",a+1n],["Z",1n],["W",1n]]);
A(a>=2n&&a%2n===0n);
const limits=odd.slice(0,-1).map((w,i)=>(w-1n)/4n**BigInt(i));
const reserve=limits.reduce((a,x)=>x<a?x:a,limits[0]);
A.equal(reserve,42n);
function core(expected){const j=skip(s);A(j);A.equal(j.ms,expected);s=j;t+=j.ms}
function walk(n){for(let j=0;j<n;j++){s=step(s);A(s);t++;}}
const pow=4n**BigInt(n-1);
core(36n*pow-13n);walk(29);core(72n*pow-19n);walk(7);core(72n*pow-19n);
A.equal(t,180n*pow-15n);
const sweep=odd.map((w,i)=>w+(i===n-1?10n:-10n)*4n**BigInt(i));
const right=sweep.flatMap((w,i)=>i===0?[["W",w+2n]]:[["O",2n],["W",w+1n]]);
A.deepEqual([s.q,s.l,s.r],[1,[["O",2n],["W",a],["Z",1n],["W",1n],["Z",1n],["O",1n]],right]);
if(process.env.H452_TERMINAL_END)fs.writeFileSync(process.env.H452_TERMINAL_END,JSON.stringify({s,t},(_,v)=>typeof v==="bigint"?String(v):v));
console.log("checked terminal short/tall/tall connector: initial/residual reserve",String(reserve),String(reserve-10n),"right width count",n);
