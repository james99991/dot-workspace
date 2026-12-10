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

const start=Number(process.argv[6]??94781);
for(const [d,label] of [[D[0].base,"base"],[D[2].other,"plus4"]]){
 let s=init(d,0);
 for(let i=0;i<start;i++) s=skip(s)??step(s);
 A.equal(s.q,1);
 A.deepEqual(s.r.slice(0,3),[["O",1n],["Z",1n],["O",1n]]);
 const W=s.r.slice(3).flatMap(([tag,w],i)=>{if(i%2){A(tag==="O"&&w===2n);return []}
  A(tag==="W"&&w>=2n&&w%2n===0n);return [String(w-1n)];});
 console.log(JSON.stringify({label,W}));
}
