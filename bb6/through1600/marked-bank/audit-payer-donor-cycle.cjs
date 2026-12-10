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
function findDonor(s){
 let ms=0n;
 for(let j=0;j<cap;j++){
  const {q,l,r}=s;
  if(q===4&&r.length===5&&r[0][0]==="W"&&r[0][1]===2n&&r[1][0]==="O"&&r[1][1]===2n&&
    r[2][0]==="W"&&r[3][0]==="O"&&r[3][1]===2n&&r[4][0]==="W"&&r[4][1]===10n&&r[2][1]>0n&&(r[2][1]&(r[2][1]-1n))===0n&&
    l.length>=5&&l.length%2===1&&l[0]?.[0]==="O"&&l[0][1]===3n&&l[1]?.[0]==="W"&&l[1][1]>=3n&&
    l.at(-1)?.[0]==="O"&&l.at(-1)[1]===2n&&l.at(-2)?.[1]===2n&&
    l.slice(2,-1).every(([tag,v],i)=>i%2===0?tag==="Z"&&v===2n:tag==="W"&&v>=2n&&v%2n===0n)){
    return {calls:j,scaleBits:r[2][1].toString(2).length-1,clockDigits:String(ms).length,L:l.filter(([k])=>k==="W").map(([,w])=>w)};
  }
  const a=skip(s),y=a??step(s);if(!y)return {haltProposal:j};
  ms+=a?.ms??1n;s=y;
 }
 return {cap};
}


const start=Number(process.argv[7]??151327);
const replacer=(_,v)=>typeof v==="bigint"?String(v):v;
function diff(a,b){
 return a.flatMap((w,i)=>w===b[i]?[]:[{i,delta:String(b[i]-w),unitDepth:a.length-i-1}]);
}
let saved=[];
for(const [d,label] of [[D[0].base,"base"],[D[2].other,"plus4"]]){
 let s=init(d,0);
 for(let j=0;j<start;j++)s=skip(s)??step(s);
 const {L,...r}=findDonor(s);
 if(!L){console.log(JSON.stringify({label,after:start,...r}));continue;}
 const differences=diff(d.L.map(BigInt),L);
 console.log(JSON.stringify({label,after:start,...r,leftWidths:L.length,diffCount:differences.length,
   firstDiffs:differences.slice(0,5),lastDiffs:differences.slice(-5)}));
 saved.push({label,opening:d.L,closing:L,...r,firstDiffs:differences.slice(0,5)});
}
if(saved.length===2){
 const between=diff(saved[0].closing,saved[1].closing);
 console.log(JSON.stringify({between:between.length,firstBetween:between.slice(0,5),lastBetween:between.slice(-5)}));
}
if(process.env.H452_CYCLE_OUTPUT)fs.writeFileSync(process.env.H452_CYCLE_OUTPUT,JSON.stringify(saved,replacer));
