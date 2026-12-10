"use strict";
// Verify the counted proposal matches the canonical 33-call sweep
// in both exact clock and all widths. This is not a rooted Lean proof.
const A=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const row=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:row.s.q,l:row.s.l.map(([k,w])=>[k,BigInt(w)]),r:row.s.r.map(([k,w])=>[k,BigInt(w)])};
const L=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng)) s.l[L.at(-1-Number(d))][1]=BigInt(w);
const index=Number(process.argv[5]||5008);
for(let j=0;j<index;j++)s=skip(s)??step(s);
A.equal(s.q,1);
const same=([t,w],q,v)=>A(t===q&&w===v);
same(s.l[0],"O",3n);same(s.l[2],"Z",1n);same(s.l[4],"O",1n);
const v=(i,k)=>{const [t,w]=s.l[i];A(t==="W"&&w>=k&&(w-k)%2n===0n);return (w-k)/2n;};
let a=v(1,5n),b=v(3,4n),c=v(5,3n),d=v(7,2n);
const W=[];
let q=8;
while(s.l[q]?.[0]==="Z"){
 same(s.l[q],"Z",2n);W.push(v(q+1,2n));q+=2;
}
const T=s.l.slice(q), K=W.length;
const V=s.r.flatMap(([t,w])=>t==="W"?[w-1n]:[]);
A(V.length>=2&&V[0]>=13n);
for(let i=0;i<3;i++)same(s.r[i],["O","Z","O"][i],1n);
for(let i=0;i<V.length-1;i++)same(s.r[4+2*i],"O",2n);
const reserve=k=>4n**BigInt(k+1)-4n;
const J=reserve(K);
if(process.env.H452_CANONICAL_JSON==="1"){
 console.log(JSON.stringify({a,b,c,d,p:(V[0]-13n)/2n,R:V.slice(1),W,T},(k,v)=>typeof v==="bigint"?String(v):v));
 process.exit(0);
}

A(V.every((w,i)=>w%2n===1n&&(i===V.length-1||w>=J*4n**BigInt(i)+1n)));
const writes=[];
for(let i=0;i<K;i++){
 A(a>=6n&&b>=1n&&d>=1n&&reserve(K-1-i)<=2n*a,"left budget "+i);
 writes.push(2n*a+1n);
 [a,b,c,d]=[b-1n,c,d-1n,W[i]];
}
const pred= writes.reverse().map((w,i)=>w-reserve(i)).concat(V.map((w,i)=>w+(i===V.length-1?1n:-1n)*J*4n**BigInt(i)));
const newL=[["O",3n],["W",2n*a+5n],["Z",1n],["W",2n*b+4n],["O",1n],["W",2n*c+3n],["Z",2n],["W",2n*d+2n],...T];
const newR=[["O",1n],["Z",1n],["O",1n],...pred.flatMap((w,i)=>i===0?[["W",w+1n]]:[["O",2n],["W",w+1n]])];
let elapsed=0n;
for(let j=0;j<33*K;j++){
 const z=skip(s); s=z??step(s); A(s);
 elapsed+=z?.ms??1n;
}
A.equal(s.q,1);A.deepEqual(s.l,newL);A.deepEqual(s.r,newR);
A.equal(elapsed+BigInt(K)+72n*4n**BigInt(V.length-1),72n*4n**BigInt(V.length-1+K));
console.log(JSON.stringify({firstCall:index,repeats:K,lastCall:index+33*K,oldRight:V.length,newRight:pred.length,tailLeft:T.length,exactClockDigits:String(elapsed).length,kernelVerified:false}));
