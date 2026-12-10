"use strict";
// Prepared-model check: none of these entry tapes is asserted reachable from blank.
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
const bank=ws=>ws.flatMap((w,i)=>i===0?[["W",w]]:[["O",2n],["W",w]]);
const feed=ws=>[["O",1n],["Z",1n],["O",1n],...bank(ws)];
const move=x=>{const z=skip(x),v=z??step(x);A(v);
 return [{q:v.q,l:v.l,r:v.r},z?.ms??1n];
};
const run=(x,n,cores)=>{
 let t=0n;
 for(let i=0;i<n;i++){
  const [v,c]=move(x);
  if(cores!==null)A.equal(c!==1n,cores.includes(i),`offset ${i} in ${n}`);
  t+=c;x=v;
 }
 return [x,t];
};
const entry=(a,b,c,N,T)=>({q:4,l:[["O",3n],["W",a],["Z",2n],["W",b],["Z",2n],["W",c],...T],r:bank([2n,N,10n])});
const bound=(a,b,c,N,T)=>({q:1,l:[["O",3n],["W",a+2n],["Z",1n],["W",b],["O",1n],["W",c-1n],...T],r:feed([N-4n,26n])});
const route58=x=>{
 A.equal(x.q,4);
 const a=x.l[1][1],b=x.l[3][1],c=x.l[5][1],N=x.r[2][1],T=x.l.slice(6);
 A(a>=3n&&a%2n===1n&&b>=2n&&c>=2n&&b%2n===0n&&c%2n===0n&&N>=6n&&N%2n===0n);
 A.deepEqual(x,entry(a,b,c,N,T));
 const [y,t]=run(x,58,[11,19,44]);
 A.deepEqual(y,bound(a,b,c,N,T));
 A.equal(t,292n);
 return y;
};
const canonical=(x,narrow)=>{
 A.equal(x.q,1);
 const a=x.l[1][1],b=x.l[3][1],c=x.l[5][1],d=x.l[7][1],T=x.l.slice(8);
 A.deepEqual(x.l.slice(0,8),[["O",3n],["W",a],["Z",1n],["W",b],["O",1n],["W",c],["Z",2n],["W",d]]);
 A(a>=5n&&a%2n===1n&&b>=4n&&b%2n===0n&&c>=1n&&c%2n===1n&&d>=2n&&d%2n===0n);
 if(narrow){A.equal(d,2n);A.deepEqual(T,[["O",2n]]);}
 else{A.equal(T[0][0],"Z");A.equal(T[0][1],2n);A.equal(T[1][0],"W");}
 const V=x.r.filter(([k])=>k==="W").map(([,w])=>w),n=V.length;
 A(n>=1);A.deepEqual(x.r,feed(V));
 for(let i=0;i<n;i++)A(V[i]%2n===0n&&V[i]>=(i+1===n?2n:2n+12n*pp(i)));
 const F=V.map((w,i)=>w+(i+1===n?1n:-1n)*12n*pp(i));
 const [y,t]=run(x,33,[0,19]);
 A.equal(y.q,1);
 A.deepEqual(y.l,[["O",3n],["W",b-1n],["Z",1n],["W",c+1n],["O",1n],["W",d-1n],...T]);
 A.deepEqual(y.r,feed([a-3n,...F])); A.equal(t,216n*pp(n-1)-1n);
 return [y,t,a];
};
for(let i=0;i<215510;i++)[s]=move(s);
s=route58(s);
const initialWidth=s.r[3][1],k=1293;
const oldThreshold=4n*(pp(k)-1n);
A(initialWidth-2n>=oldThreshold);
const turnFloor=r=>256n*pp(r)-4n;
A(initialWidth-2n>=turnFloor(k-1));
let minRatio=null,t=0n;
for(let i=0;i<k;i++){
 const [out,dt,a]=canonical(s,i===k-1);
 const rem=k-i-1;
 if(rem>0){
  A(a-5n>=turnFloor(rem-1));
  const guard=4n*(pp(rem)-1n);
  A(a-5n>=guard);
  const ratio=(a-5n)/guard;
  minRatio=minRatio===null||ratio<minRatio?ratio:minRatio;
 }
 t+=dt;s=out;
}
A.equal(t,288n*(pp(k)-1n)-BigInt(k));
A.deepEqual(s.l,[["O",3n],["W",418867589n],["Z",1n],["W",7149314n],["O",1n],["W",1n],["O",2n]]);
A.equal(s.r.filter(([k])=>k==="W").length,1295);
// The split in the next 108 dispatches is already covered by
// bH452NormalizeEndOfSweepToTurn. Check its full boundary at this donor.
const topA=s.l[1][1],topB=s.l[3][1],old=s.r.filter(([k])=>k==="W").map(([,w])=>w);
A(topA>=19n&&topA%2n===1n&&topB>=6n&&topB%2n===0n);
A(old.length>=2&&old.every(w=>w%2n===0n));
for(let i=0;i+1<old.length;i++)A(old[i]>=2n+60n*pp(i));
A(old.at(-1)>=2n);
const [turn,dt]=run(s,108,null);
const turnRight=old.map((w,i)=>w+(i+1===old.length?1n:-1n)*60n*pp(i));
A.equal(dt,1080n*pp(old.length-1)+14n);
A.deepEqual(turn,{q:5,l:[["O",1n],["Z",3n],["W",topB-4n],["Z",2n],["W",2n],["O",2n]],r:[["Z",1n],["O",1n],...bank([topA-16n,...turnRight])]});
let synthetic58=0,underpaid58=0,syntheticNarrow=0;
for(const a of [3n,5n,13n,67n])for(const b of [2n,4n,18n,204n])for(const c of [2n,4n,24n,304n])for(const T of [[],[["Z",2n],["W",4n]],[["O",2n]]]){
 for(const N of [6n,8n,10n,102n,1024n]){route58(entry(a,b,c,N,T));synthetic58++;}
 for(const N of [2n,4n]) {
  const x=entry(a,b,c,N,T);
  let u=x,j=0;
  for(;j<58;j++){const v=skip(u);if(!!v!==[11,19,44].includes(j))break;u=v??step(u);if(!u)break;}
  A(j<58);underpaid58++;
 }
}
for(const a of [17n,19n,63n])for(const b of [6n,8n,32n])for(const c of [3n,5n,35n])for(const n of [1,2,3,7,18]){
 const V=Array.from({length:n},(_,i)=>i+1===n?2n:2n+12n*pp(i));
 canonical({q:1,l:[["O",3n],["W",a],["Z",1n],["W",b],["O",1n],["W",c],["Z",2n],["W",2n],["O",2n]],r:feed(V)},true);
 syntheticNarrow++;
}
console.log({prepared:true,entryCalls:58,entryMacros:292,fullTransfers:1292,narrow:1,endpoint:258237,turnEndpoint:258345,oldHeadRatio:String((initialWidth-2n)/oldThreshold),minDepositRatio:String(minRatio),synthetic58,underpaid58,syntheticNarrow});
