"use strict";
// Prepared-model regression; this does not assert blank reachability.
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const raw=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:raw.s.q,l:raw.s.l.map(([k,w])=>[k,BigInt(w)]),r:raw.s.r.map(([k,w])=>[k,BigInt(w)])};
const names=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng))s.l[names.at(-1-Number(d))][1]=BigInt(w);
const pp=i=>4n**BigInt(i);
const feed=V=>[["O",1n],["Z",1n],["O",1n],...V.flatMap((w,i)=>i===0?[["W",w]]:[["O",2n],["W",w]])];
const unpack=R=>R.filter(([k])=>k==="W").map(([,w])=>w);
const debit=(k,V)=>V.map((w,i)=>w+(i+1===V.length?1n:-1n)*k*pp(i));
function move(x,want){
 const z=want?skip(x):null,y=z??step(x);
 A(y);
 if(want)A(z);
 return [{q:y.q,l:y.l,r:y.r},z?.ms??1n];
}
function route(x,n,cores){
 let t=0n;
 for(let i=0;i<n;i++){const [y,c]=move(x,cores.includes(i));t+=c;x=y;}
 return [x,t];
}
function sixty(x){
 const a=x.l[1][1],b=x.l[3][1],V=unpack(x.r);
 A(x.q===1&&a>=9n&&a%2n===1n&&b>=4n&&b%2n===0n);
 A.deepEqual(x.l,[["O",3n],["W",a],["Z",1n],["W",b],["O",1n],["W",1n],["O",2n]]);
 A.deepEqual(x.r,feed(V));
 A(V.length>=2&&V.every((v,i)=>v%2n===0n&&v>=(i+1===V.length?2n:2n+28n*pp(i))));
 const [y,t]=route(x,60,[0,19,30]);
 A.deepEqual(y,{q:1,l:[["O",3n],["W",b-2n],["O",2n],["W",1n],["Z",1n],["O",1n]],r:feed([a-7n,...debit(28n,V)])});
 A.equal(t,504n*pp(V.length-1)+6n);
 return y;
}
function align(x){
 const a=x.l[1][1],T=x.l.slice(4),V=unpack(x.r),[v,...R]=V;
 A(x.q===1&&a>=4n&&a%2n===0n&&v>=6n&&v%2n===0n);
 A.deepEqual(x.l.slice(0,4),[["O",3n],["W",a],["O",2n],["W",1n]]);
 A.deepEqual(x.r,feed(V));
 A(R.length&&R.every((w,i)=>w%2n===0n&&w>=(i+1===R.length?2n:2n+16n*pp(i))));
 const [y,t]=route(x,15,[0]);
 A.deepEqual(y,{q:1,l:[["O",3n],["W",v-4n],["O",2n],["W",a-1n],["Z",1n],["W",1n],...T],r:feed(debit(16n,R))});
 A.equal(t,72n*pp(R.length)-5n);
 return y;
}
for(let j=0;j<310216;j++)s=skip(s)??step(s);
s=sixty(s);s=align(s);
A.equal(unpack(s.r).length,1296);
let tests60=0,tests15=0;
for(const a of [9n,11n,63n,2057n])for(const b of [4n,6n,24n,210n])for(const n of [2,3,7,18])for(const pad of [0n,2n,6n,40n]){
 const V=Array.from({length:n},(_,i)=>i+1===n?2n+pad:2n+pad+28n*pp(i));
 sixty({q:1,l:[["O",3n],["W",a],["Z",1n],["W",b],["O",1n],["W",1n],["O",2n]],r:feed(V)});tests60++;
}
for(const a of [4n,6n,14n,2112n])for(const v of [6n,8n,24n,214n])for(const n of [2,3,7,18])for(const T of [[],[["Z",1n],["O",1n]],[["O",3n],["W",1n]]]){
 const R=Array.from({length:n-1},(_,i)=>i+2===n?2n:2n+16n*pp(i));
 align({q:1,l:[["O",3n],["W",a],["O",2n],["W",1n],...T],r:feed([v,...R])});tests15++;
}
console.log({prepared:true,entry:310216,after60:310276,after15:310291,tests60,tests15});
