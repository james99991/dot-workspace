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

const start=Number(process.argv[6]??94781), count=Number(process.argv[7]??19);
const kind=a=>!a?"literal":a.ffour?"ffour":a.apacket?"ap":a.aodd?"ao":a.along?"al":"B";
function check(d,label) {
 let s=init(d,0);
 for(let i=0;i<start;i++) s=skip(s)??step(s);
 let q=[],clock=0n,minimum=null,initialDigitRun=null,exitQuotient=null;
 for(let k=0;k<count;k++){
  try {
  const L=s.l.slice(4),p=s.r[3][1], a=(s.l[1][1]-8n)/2n,
    b=(p-14n)/2n, z=s.l[3][1]-5n;
  A.equal(s.q,1);
  A.deepEqual(s.l.slice(0,4),[["O",3n],["W",2n*a+8n],["O",2n],["W",z+5n]]);
  A(a>=0n&&b>=3n&&z>=0n);
  A.deepEqual(s.r.slice(0,4),[["O",1n],["Z",1n],["O",1n],["W",2n*b+14n]]);
  const W=s.r.filter(([tag])=>tag==="W").map(([,w])=>w).slice(1);
  const markedDepth=1292-k, marked=W[markedDepth-1]-2n, unit=4n**BigInt(markedDepth);
  q.push(Number(marked/unit));exitQuotient=Number(marked/unit);
  if(k===0) {
   initialDigitRun=0;
   for(let p=unit/4n;p>0n&&(marked/p)%4n===3n;p/=4n)initialDigitRun++;
  }
  let fee=48n;const after=W.map((w,i)=>{
   A(w>=2n&&w%2n===0n);
   const v=i+1===W.length?w+fee:w-fee;
   A(v>=2n,`underpaid right depth ${i+1}: quotient ${(w-2n)/(fee/12n)}, requires 12`);
   if(i+1<W.length){const slack=(w-2n)/(fee/48n)-48n;minimum=minimum===null||slack<minimum?slack:minimum;}
   fee*=4n; return v;
  });
  const rel=216n*4n**BigInt(W.length)-11n;
  let actual=0n, skipped=[];
  for(let i=0;i<49;i++){
   const j=skip(s);
   if(j){A.equal(kind(j),"B");skipped.push(i)}
   actual+=j?.ms??1n;s=j??step(s);A(s);
  }
  A.deepEqual(skipped,[0,8,34]);
  A.equal(actual,rel);
  clock+=rel;
  A.equal(s.q,1);
  A.deepEqual(s.l,[["O",3n],["W",2n*b+2n],["O",2n],["W",2n*a+5n],
    ["Z",1n],["W",1n],["Z",1n],["W",z+3n],...L]);
  A.deepEqual(s.r,[["O",1n],["Z",1n],["O",1n],["W",after[0]],
    ...after.slice(1).flatMap(w=>[["O",2n],["W",w]])]);
  } catch(e) {return {label,firstIncompleteBlock:k,call:start+49*k,initialDigitRun,exitQuotient,minimumReserveBeyondFee:minimum===null?null:String(minimum),error:String(e).slice(0,250)};}
 }
 return {label,blocks:count,initialDigitRun,minimumReserveBeyondFee:minimum===null?null:String(minimum),
   markedQuotientRange:[Math.min(...q),Math.max(...q)],relativeTimeDigits:String(clock).length,prepared:true};
}
for(const [d,label] of [[D[0].base,"baseline"],[D[2].other,"plus4"]])
 console.log(JSON.stringify(check(d,label)));
