"use strict";
// Compute only a proposed endpoint. Lean must still certify all the transitions.
const fs=require("node:fs"),a=require("node:assert/strict");
const {step}=require("../h452-frontier-big.cjs"),{skip}=require("../h452-fast-counted.cjs");
const src=fs.readFileSync(process.argv[2],"utf8").trim().split("\n").map(JSON.parse).at(-1);
const L=xs=>xs.map(([t,v])=>[t,BigInt(v)]), s0={q:src.s.q,l:L(src.s.l),r:L(src.s.r)};
const n=BigInt(src.i), N=2n**648n;
const j=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const conf=s=>({q:s.q,l:s.l,r:s.r});
const tst=(x,t,w)=>x?.[0]===t&&x[1]===w;
function donor(s){
 const {q,l,r}=s;
 return q===4&&l.length>=5&&l.length%2===1&&tst(l[0],"O",3n)&&
  l[1]?.[0]==="W"&&l[1][1]>=3n&&l[1][1]%2n===1n&&tst(l.at(-1),"O",2n)&&
  tst(l.at(-2),"W",2n)&&l.slice(2,-1).every(([t,w],i)=>i%2?t==="W"&&w%2n===0n:t==="Z"&&w===2n)&&
  r.length===5&&tst(r[0],"W",2n)&&tst(r[1],"O",2n)&&r[2][0]==="W"&&
  tst(r[3],"O",2n)&&tst(r[4],"W",10n);
}
a(donor(s0));a(tst(s0.r[2],"W",N));a.equal(s0.l.length,647);
let s=s0,t=n,calls=0;
do{
 const g=skip(s),y=g??step(s);a(y);
 s=y;t+=g?g.ms:1n;
 a(++calls<=2000000,"First depletion proposed replay exhausted its call budget");
}while(!donor(s));
a(tst(s.r[2],"W",16n*N));
a.equal(s.l.length,651);
a.equal(t-n,114453166336602113748008151644072059726729176965625652869844848389681058391739206639250650531260885070224709533371528616446677134117022732874858163047096464408684732986040146714646066052508641383078638n);
console.error(`First depletion proposed: ${calls} counted calls`);
console.log(j({i:n,s:conf(s0)}));console.log(j({i:t,s:conf(s)}));
