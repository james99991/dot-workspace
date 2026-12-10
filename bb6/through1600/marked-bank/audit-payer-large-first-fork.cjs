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

let s=init(D[0].base,0), t=init(D[2].other,0);
const kind=a=>!a?"literal":a.ffour?"ffour":a.apacket?"ap":a.aodd?"ao":a.along?"al":"B";
const at=(s,d)=> (s.r[3+2*d][1]-2n)>>(2n*BigInt(d));
function guards(s){
 A(s.q===1&&s.l[0][0]==="O"&&s.l[0][1]===3n&&s.l[1][0]==="W"&&s.l[1][1]>=3n);
 A(s.r[0][0]==="O"&&s.r[0][1]===1n&&s.r[1][0]==="Z"&&s.r[1][1]===1n&&s.r[2][0]==="O"&&s.r[2][1]===1n);
 const failed=[], depthCount=(s.r.length-2)/2;
 for(let d=0;d<depthCount;d++){
  const i=3+2*d,[tag,w]=s.r[i]; A(tag==="W"&&w%2n===0n&&w>=2n);
  if(i+1<s.r.length){A(s.r[i+1][0]==="O"&&s.r[i+1][1]===2n); if(at(s,d)<4n)failed.push(d);}
 }
 return failed;
}
let zero=[],p51=null;
for(let j=0;j<=cap;j++){
 const a=skip(s),b=skip(t), f=kind(a),g=kind(b);
 A.equal(s.q,t.q); A.equal(s.l.length,t.l.length); A.equal(s.r.length,t.r.length);
 if(f!==g||(a?.ms??1n)!==(b?.ms??1n)){
  const failed=[guards(s),guards(t)], d=failed[0][0];
  const entry=[s,t].map(x=>x.r[3+2*d][1]);
  const actual=[a??step(s),b??step(t)];A(actual[0]&&actual[1]);
  console.log(JSON.stringify({fork:j,f,g,failed,depth:d,token:3+2*d,
    q:[String(at(s,d)),String(at(t,d))],difference:String(entry[1]-entry[0]),outModes:actual.map(z=>z.q),zero,oldMin:p51,prepared:true}));
  process.exit();
 }
 if(j>=90000&&f==="B"&&s.l[1][1]>=3n){
  for(let i=3;i<s.r.length-1;i+=2){
    if(s.r[i][1]===t.r[i][1])continue;
    const d=(i-3)/2,u=at(s,d),v=at(t,d);
    if(u===4n||v===4n)zero.push({j,d,q:[Number(u),Number(v)]});
  }
 }
 if(j===42795)p51=[at(s,1293),at(t,1293)].map(Number);
 s=a??step(s);t=b??step(t);A(s&&t,"stopped");
}
throw Error("No fork within "+cap);
