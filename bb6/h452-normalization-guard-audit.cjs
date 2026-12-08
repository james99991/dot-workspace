"use strict";
const A=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const [root,...files]=process.argv.slice(2);
const {step}=require(path.resolve(root)+"/h452-frontier-big.cjs"),{skipCountOnly:skip}=require(path.resolve(root)+"/h452-fast-counted.cjs");
const four=n=>4n**BigInt(n);
const seen=new Set();
for(const file of files)for(const l of fs.readFileSync(file,"utf8").trim().split("\n")){
 const row=JSON.parse(l);
 if(![2,12,21,30,39].includes(row.index)||seen.has(row.index)||!row.before?.[348])continue;
 const old=row.before.map(BigInt),h=old.length,N=BigInt(row.beforeScale);
 if(3n*old[348]+76250530n!==136n*four(h-350))continue;
 seen.add(row.index);
 let s={q:4,l:[["O",3n],...old.flatMap((w,i)=>i===h-1?[["W",w]]:[["W",w],["Z",2n]]),["O",2n]],r:[["W",2n],["O",2n],["W",N],["O",2n],["W",10n]]};
 let t=0n,k=0;
 for(;k<4000000;k++){
  if(s.q===1&&s.l[0]?.[0]==="W"&&s.l[0][1]===256n*N+2n&&s.r.length===1&&s.r[0][0]==="O"&&s.r[0][1]===1n)break;
  const a=skip(s)??step(s);A(a);t+=a.ms??1n;s=a;
 }
 A(k<4000000,row.index);
 const ws=s.l.filter(([k])=>k==="W").map(([,v])=>v),[x,y,z,u,v,...tail]=ws;
 const C=76250534n*four(353), expected=[256n*N+2n,64n*N+2n-C,16n*N+C/4n+2783242n,
  228n*N+C/16n-881248n,25n*N+C/64n-34800n,33n*N/4n+C/256n-316n,N/16n+C/1024n-24n];
 A.deepEqual(ws.slice(0,7),expected);
 let a=(y-5n)/2n,b=(z-4n)/2n,c=(u-3n)/2n,d=(v-2n)/2n,p=(x-16n)/2n;
 const W=tail.map(w=>(w-2n)/2n);
 let base=(2n*p+12n)/(four(W.length)), steps=0, amin=1000000000n;
 for(const e of W){
   const h=W.length-steps-1, budget=192n*four(h)-4n;
   const bb=(2n*a+4n)/four(h);
   if(bb<amin)amin=bb;
   A(a>=6n&&b>=1n&&d>=1n&&2n*a>=budget,row.index+":"+steps);
   [a,b,c,d,p]=[b-1n,c,d-1n,e,a-6n];++steps;
 }
 A(base>=192n);A(a>=30n&&b>=8n&&c>=1n&&d===0n&&p>=88n);
 console.log(JSON.stringify({index:row.index,h,countedCallsToBarePeel:k,macroClockDigits:String(t).length,steps,end:[a,b,c,d,p].map(String),minimumNewRailSlope:String(amin),initialRailSlope:String(base)}));
}
A(seen.size>0);
