"use strict";
// Reproduce matching quotient vectors and distinguish literal access to
// the differing widths from mere matching of accelerated schedules.
// Arguments: model directory, donor json at -2, +2, +4, call cap.
const fs=require("node:fs"),path=require("node:path"),A=require("node:assert/strict");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const D=process.argv.slice(3,6).map(f=>JSON.parse(fs.readFileSync(f,"utf8")));
const cap=Number(process.argv[6]??90000);
function init(d,k){
 let L=d.L.map(BigInt), Q=(2n**BigInt(d.scaleBits))/1024n;
 for(let j=0;j<k;j++){
  const charge=256n*Q+(132992n*Q-775823n)/3n;
  A(L[0]>=charge);
  const old=L.slice(1,-1).reverse().map((w,i)=>{
   const debit=14n*4n**BigInt(i+1);A(w>=debit+2n);return w-debit;
  }).reverse();
  L=[1179136n*Q+4824759n,L[0]+2n-charge,...old,2n]; Q*=4n;
 }
 A(L.at(-1)===2n&&(L[0]%2n===1n));
 return {Q,L,q:4,l:[["O",3n],["W",L[0]],...L.slice(1).flatMap(w=>[["Z",2n],["W",w]]),["O",2n]],r:[["W",2n],["O",2n],["W",1024n*Q],["O",2n],["W",10n]]};
}

const j0=Number(process.argv[6]??94781), count=Number(process.argv[7]??49), base=D[0].base;
let s=init(base,0), t=init(D[2].other,0);
const run=x=>skip(x)??step(x);
for(let j=0;j<j0;j++){s=run(s);t=run(t)}
const serial=x=>x.map(([k,w])=>k+(w<10000000000n?String(w):"b"+w.toString(2).length)).join(" ");
for(let j=0;j<=count;j++){
 let a=skip(s),b=skip(t);
 const mark=s.r.flatMap(([k,w],i)=>{if(k!=="W"||w===t.r[i]?.[1])return [];
  if(i<3||i%2===0||s.r[0][0]!=="O"||s.r[1][0]!=="Z"||s.r[2][0]!=="O")return [];
  const d=(i-3)/2,u=4n**BigInt(d),q=(w-2n)/u;
  return q<25n?[[d,Number(q),Number(((w-2n)%u)/(u/4n||1n))]]:[];
 });
 console.log(JSON.stringify({j:j+j0,offset:j,q:s.q,kind:a?(a.ffour?"ffour":a.apacket?"ap":a.aodd?"ao":a.along?"al":"B"):"lit",
   l:serial(s.l.slice(0,12)),r:serial(s.r.slice(0,12)),lens:[s.l.length,s.r.length],mark,equalSkip:(a?.ms??1n)===(b?.ms??1n)}));
 if(j<count){s=a??step(s);t=b??step(t);A(s&&t)}
}
