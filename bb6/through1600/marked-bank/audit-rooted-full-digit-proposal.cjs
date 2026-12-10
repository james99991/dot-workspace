"use strict";
// Independent counted replay of the prepared lower proposal, NOT a blank-tape proof.
// The exact marked deficit is checked separately by Lean against the rooted carrier.
const A=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const src=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:src.s.q,l:src.s.l.map(([k,w])=>[k,BigInt(w)]),r:src.s.r.map(([k,w])=>[k,BigInt(w)])};
const names=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng)) s.l[names.at(-1-Number(d))][1]=BigInt(w);
let j=0, clock=0n;
const advance=()=>{const z=skip(s),y=z??step(s);A(y,"unexpected stop at counted call "+j);const m=z?.ms??1n;clock+=m;s=y;j++;return m;};
while(j<43161) advance();
const p=d=>4n**BigInt(d);
const right=V=>[["O",1n],["Z",1n],["O",1n],...V.flatMap((w,i)=>i===0?[["W",w+1n]]:[["O",2n],["W",w+1n]])];
const bank=()=>s.r.filter(([k])=>k==="W").map(([,w])=>w-1n);
const entry=bank(), i=1136, K=769;
A.equal(entry.length,1286);
A.deepEqual(s.r,right(entry));
const g=16n*p(i)+1n-entry[i];
A(g>p(368)&&g<p(369));
for(let d=0;d<entry.length;d++){
 const w=entry[d];
 A.equal(w%2n,1n);
 if(d+1<entry.length){
   const f=d<K?16n*p(d)+3n:16n*(p(d)-p(d-K))+1n;
   A(w>=f);
 }
}
A(entry[i]<16n*(p(i)-p(i-770))+1n);
const startClock=clock;
for(let k=0;k<K;k++){
 const [w,...R]=bank(), b=(w-13n)/2n, a=(s.l[1][1]-8n)/2n, z=s.l[3][1]-5n;
 A.equal(s.q,1);
 A.deepEqual(s.l.slice(0,4),[["O",3n],["W",2n*a+8n],["O",2n],["W",z+5n]]);
 const predictedL=[["O",3n],["W",2n*b+2n],["O",2n],["W",2n*a+5n],["Z",1n],["W",1n],["Z",1n],["W",z+3n],...s.l.slice(4)];
 const predictedR=right(R.map((v,d)=>v+(d===R.length-1?1n:-1n)*48n*p(d)));
 const duration=72n*p(R.length)-19n,t=clock;
 for(let h=0;h<49;h++) A.equal(advance(),[0,8,34].includes(h)?duration:1n,[j,k,h].join(":"));
 A.equal(clock-t,3n*duration+46n);
 A.deepEqual(s.l,predictedL);
 A.deepEqual(s.r,predictedR);
}
const remaining=bank(),q=(remaining[i-K]-1n)/p(i-K);
A.equal(clock-startClock,72n*(p(entry.length)-p(remaining.length))-11n*BigInt(K));
A(q<12n);
const digits=[], offsets=[[],[0],[0,8],[0,8,34]], literals=[7,14,39,46];
const mixedClock=clock,mixedCall=j;
for(let d=i-K;d>0;d--){
 const W=bank(), x=W[d]-1n, m=Number(x/p(d+1)), [w,...R]=W;
 A(m<=3&&w>=19n&&w%2n===1n);
 digits.push(m);
 const charge=16n*BigInt(m);
 const U=R.map((v,e)=>v+(e===R.length-1?1n:-1n)*charge*p(e));
 A(U.every(v=>v>=1n&&v%2n===1n));
 const a=(s.l[1][1]-8n)/2n,b=(w-19n)/2n,z=s.l[3][1]-5n,L=s.l.slice(4);
 const l=m===0?[["O",2n],["W",z+5n],...L]:m===1?[["Z",1n],["W",z+5n],...L]:m===2?[["O",2n],["W",1n],["Z",1n],["W",z+3n],...L]:[["Z",1n],["W",1n],["Z",1n],["W",z+3n],...L];
 const A2=b+BigInt(6-2*m),Z2=2n*a+BigInt(3-m);
 const expectedL=[["O",3n],["W",2n*A2+8n],["O",2n],["W",Z2+5n],...l];
 const t=clock,duration=72n*p(R.length)-19n;
 for(let h=0;h<literals[m]+m;h++) A.equal(advance(),offsets[m].includes(h)?duration:1n,[j,d,h].join(":"));
 A.equal(clock-t,BigInt(m)*duration+BigInt(literals[m]));
 A.deepEqual(s.r,right(U));
 A.deepEqual(s.l,expectedL);
 A.equal(bank()[d-1]-1n,x%p(d+1));
}
const prefix=digits.reduce((v,m)=>4n*v+BigInt(m),0n);
A.equal(clock-mixedClock+19n*BigInt(digits.reduce((a,b)=>a+b,0)),
 72n*prefix*p(bank().length)+BigInt(digits.reduce((a,b)=>a+literals[b],0)));
console.log({prepared:true,mixedCall,endCall:j,digits:digits.join(""),count:digits.length,
  digitCounts:offsets.map((_,m)=>digits.filter(d=>d===m).length),storedHead:String(bank()[0]),remaining:bank().length});
const next=[];
console.log({prepared:true,entryCall:43161,tripleBlocks:K,endCall:80842,
  remaining:remaining.length,limiterDepth:i-K,limiterQuotient:String(q),nextAcceleratedOffsets:next});
