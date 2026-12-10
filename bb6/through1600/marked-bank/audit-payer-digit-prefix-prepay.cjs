"use strict";
// One pass over entry rail widths using a prefix of one marked payload.
// The accelerated simulator is used solely to reach the prepared entry.
// Arguments: model directory, donor json at -2, +2, +4, call cap.
const fs=require("node:fs"),path=require("node:path"),A=require("node:assert/strict");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const D=process.argv.slice(3,6).map(f=>JSON.parse(fs.readFileSync(f,"utf8")));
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

const start=Number(process.argv[6]??132805), cap=Number(process.argv[7]??450), depth0=Number(process.argv[8]??516);
const kind=a=>!a?"literal":a.ffour?"ffour":a.apacket?"ap":a.aodd?"ao":a.along?"al":"B";
function check(d,label) {
 let s=init(d,0);
 for(let i=0;i<start;i++) s=skip(s)??step(s);
 const all=s.r.filter(([tag])=>tag==="W").map(([,w])=>w-1n);
 A(cap<all.length&&cap<=depth0);
 const x=all[depth0]-1n;
 A(x>=0n&&x<4n**BigInt(depth0+2));
 const digits=Array.from({length:cap},(_,t)=>Number(x/4n**BigInt(depth0+1-t)%4n));
 const plan=[0n];
 for(const m of digits)plan.push(4n*plan.at(-1)+BigInt(m));
 const g=all.map((w,i)=>{
   A(w%2n===1n);
   if(i+1===all.length)return null; // terminal receives credits, never promoted here
   const b=Math.min(i,cap);
   const debit=16n*plan[b]*4n**BigInt(i-b);
   const resid=i<cap?19n:1n;
   return w-debit-resid;
 }).filter(a=>a!==null);
 A(g.every(a=>a>=0n),g.findIndex(a=>a<0n));
 const min=g.reduce((a,b)=>a<b?a:b);
 if(process.env.DIGIT_INPUT)
   fs.writeFileSync(process.env.DIGIT_INPUT+"-"+label+".json",JSON.stringify({
      widths:all.map(String),digits,L:s.l.map(([tag,w])=>[tag,String(w)])}));
 return {label,cap,depth0,widths:all.length,minimumSlack:String(min),digitCounts:
     [0,1,2,3].map(d=>digits.filter(m=>m===d).length),digits};
}
for(const [d,label] of [[D[0].base,"base"],[D[2].other,"plus4"]]) console.log(JSON.stringify(check(d,label)));
