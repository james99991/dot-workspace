"use strict";
// Prepared tapes and synthetic guard tests only; does not establish a blank prefix.
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const src=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:src.s.q,l:src.s.l.map(([k,w])=>[k,BigInt(w)]),r:src.s.r.map(([k,w])=>[k,BigInt(w)])};
const names=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng)) s.l[names.at(-1-Number(d))][1]=BigInt(w);
const pp=i=>4n**BigInt(i);
const pack=V=>V.flatMap((w,i)=>i===0?[["W",w]]:[["O",2n],["W",w]]);
const unpack=R=>R.filter(([k])=>k==="W").map(([,w])=>w);
const move=x=>{const z=skip(x), y=z??step(x);A(y);return [{q:y.q,l:y.l,r:y.r},z?.ms??1n];};
const run=(x,n,core)=>{
 let t=0n;
 for(let i=0;i<n;i++){
  const [y,dt]=move(x);A.equal(dt!==1n,i===core,`dispatch ${i} in ${n}`);t+=dt;x=y;
 }
 return [x,t];
};
const sim19=x=>{
 A.equal(x.q,1);
 const a=x.l[1][1],b=x.l[3][1],V=unpack(x.r),n=V.length;
 A.deepEqual(x.l.slice(0,4),[["O",2n],["W",a],["Z",1n],["W",b]]);
 A.deepEqual(x.r,pack(V));
 A(a>=4n&&a%2n===0n&&b>=3n&&b%2n===1n&&n>0);
 A(V[0]>=(n===1?3n:11n)&&V[0]%2n===1n);
 for(let i=1;i<n;i++)A(V[i]%2n===0n&&V[i]>=(i+1===n?2n:2n+8n*pp(i)));
 const F=V.map((w,i)=>w+(i+1===n?1n:-1n)*8n*pp(i)-(i===0?1n:0n));
 const [y,t]=run(x,19,18);
 A.equal(y.q,1);A.deepEqual(y.l,[["O",2n],["W",b-1n],...x.l.slice(4)]);
 A.deepEqual(y.r,pack([a-1n,...F]));A.equal(t,36n*pp(n)+5n);
 return [y,t,a,b];
};
const sim11=x=>{
 A.equal(x.q,1);
 const a=x.l[1][1],c=x.l[5][1],v=x.r[0][1];
 A.deepEqual(x.l.slice(0,6),[["O",2n],["W",a],["Z",1n],["W",1n],["Z",1n],["W",c]]);
 A.equal(x.r[0][0],"W");
 A(a>=2n&&a%2n===0n&&c>=1n&&c%2n===1n&&v>=3n&&v%2n===1n);
 const [y,t]=run(x,11,-1);
 A.equal(y.q,1);A.deepEqual(y.l,[["O",2n],["W",c+1n],...x.l.slice(6)]);
 A.deepEqual(y.r,[["W",a+1n],["O",2n],["W",v-1n],...x.r.slice(1)]);
 A.equal(t,11n);return y;
};
const reverse30=x=>{
 const a=x.l[1][1],v=x.r[0][1];
 A.equal(x.q,1);A(a>=2n&&a%2n===0n&&v>=3n&&v%2n===1n);
 A.deepEqual(x.l,[["O",2n],["W",a],["Z",1n],["W",1n],["Z",1n],["O",1n]]);
 A.equal(x.r[0][0],"W");
 return {q:0,l:[["O",1n],["W",1n],["O",2n]],
   r:[["W",1n],["O",2n],["W",a],["O",2n],["W",v-1n],...x.r.slice(1)]};
};
const junctions=[[86963,87216],[93600,93924],[102482,102512]].map(([from,to])=>({from,to,fast:[]}));
const key=x=>[x.q,x.l.length,x.r.length];
let idx=0;
const at=k=>{
 while(idx<k){
  const g=junctions.find(g=>g.from<=idx&&idx<g.to);
  if(g&&idx===g.from){g.start=key(s);g.t=0n;if(g.to-g.from===30)g.pred=reverse30(s);}
  const [z,t]=move(s);
  if(g){g.t+=t;if(t!==1n)g.fast.push(idx-g.from);}
  s=z;idx++;
  if(g&&idx===g.to){g.end=key(s);g.clockBits=g.t.toString(2).length;
   if(g.pred){A.deepEqual(s,g.pred);A.equal(g.t,30n);delete g.pred;}
   if(g.clockBits<64)g.clock=String(g.t);
   delete g.t;
  }
 }
 A.equal(idx,k);
};
at(87216);
const V=unpack(s.r),k=336,fee=j=>8n*(pp(j)-1n)/3n;
A.equal(V.length,160);
for(let i=0;i+1<V.length;i++)A(V[i]>=2n+(i===0?1n:0n)+pp(i)*fee(k));
let tally=0n;
for(let i=0;i<k;i++){
 const [r,t,a,b]=sim19(s);tally+=t;s=r;idx+=19;
 A(b>=5n);
 if(i+1<k)A(a>=4n+fee(k-i-1));
}
A.equal(idx,93600);A.equal(tally,12n*pp(160)*(pp(336)-1n)+5n*336n);
at(93924);
for(let i=0;i<778;i++){s=sim11(s);idx+=11;}
A.equal(idx,102482);
at(102512);
A.equal(s.q,0);A.deepEqual(s.l,[["O",1n],["W",1n],["O",2n]]);
let synthetic19=0,synthetic11=0;
for(const n of [1,2,3,7,24])for(const pad of [0n,2n,6n,40n])for(const a of [4n,6n,100n])for(const b of [3n,5n,101n]){
 const V=[(n===1?3n:11n)+pad,...Array.from({length:n-1},(_,i)=>2n+pad+(i+2===n?0n:8n*pp(i+1)))];
 sim19({q:1,l:[["O",2n],["W",a],["Z",1n],["W",b],["O",3n]],r:pack(V)});synthetic19++;
}
for(const a of [2n,4n,6n,100n])for(const c of [1n,3n,5n,101n])for(const v of [3n,5n,9n,103n])for(const R of [[],[["O",2n],["W",1001n]]]){
 sim11({q:1,l:[["O",2n],["W",a],["Z",1n],["W",1n],["Z",1n],["W",c],["O",3n]],r:[["W",v],...R]});synthetic11++;
}
let synthetic30=0;
for(const a of [2n,4n,6n,100n])for(const v of [3n,5n,9n,103n])for(const R of [[],[["O",2n],["W",1001n]]]){
 const x={q:1,l:[["O",2n],["W",a],["Z",1n],["W",1n],["Z",1n],["O",1n]],r:[["W",v],...R]};
 const [y,t]=run(x,30,-1);
 A.deepEqual(y,reverse30(x));A.equal(t,30n);synthetic30++;
}
console.log(JSON.stringify({prepared:true,paid19:336,literal11:778,covered:14972,
 synthetic19,synthetic11,synthetic30,junctions},null,2));
