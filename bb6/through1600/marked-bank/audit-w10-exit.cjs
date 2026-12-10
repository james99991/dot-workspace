"use strict";
// Independent counted-macro audit, including exact boundary widths.
const A=require("node:assert/strict"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const p=k=>4n**BigInt(k);
const F=([h,...R])=>[["O",1n],["Z",1n],["O",1n],["W",h],...R.flatMap(w=>[["O",2n],["W",w]])];
let count=0;
function test(a,b,vs,L){
 const n=vs.length+1;
 let s={q:1,l:[["O",3n],["W",a],["O",2n],["W",b],...L],r:F([10n,...vs])}, clock=0n;
 for(let j=0;j<48;j++){
   const core=(j===0||j===8)?skip(s):null;
   if(j===0||j===8) A(core);
   s=core??step(s); A(s);
   clock+=core?.ms??1n;
 }
 A.equal(s.q,1);
 A.deepEqual(s.l,[["O",3n],["W",vs[0]-32n],["O",2n],["W",2n],["O",2n],["W",a-2n],["O",2n],["W",1n],["Z",1n],["W",b-2n],...L]);
 A.deepEqual(s.r,F(vs.slice(1).map((w,i)=>w+(i+2===n-1?1n:-1n)*8n*p(i+2))));
 A.equal(clock,36n*p(n)+8n);
 count++;
}
for(let n=3;n<=30;n++)
 for(const a of [4n,6n,8n,10n,12n,100n])
  for(const b of [4n,6n,8n,10n,12n,100n]){
   const V=Array.from({length:n-1},(_,d)=>d===n-2?2n:2n+8n*p(d+1));
   test(a,b,V,[["Z",1n],["W",3n],["O",1n]]);
   test(a,b,V,[["O",2n],["W",5n],["O",1n]]);
  }
// Two-core bound is tight: lower just one interior input width by
// two; the first tall call still pays, but the second cannot pay.
let sharp=0;
for(let n=3;n<=30;n++){
 for(let d=1;d<n-1;d++){
   const V=Array.from({length:n-1},(_,i)=>i===n-2?2n:2n+8n*p(i+1));
   V[d-1]-=2n;
   let s={q:1,l:[["O",3n],["W",4n],["O",2n],["W",4n]],r:F([10n,...V])};
   s=skip(s);A(s);
   for(let j=1;j<=7;j++){s=step(s);A(s);}
   A.equal(skip(s),null);
   sharp++;
 }
}
console.log({preparedBoundaryChecks:count,oneWidthSharpnessChecks:sharp,exactClock:"36*4^n+8"});
