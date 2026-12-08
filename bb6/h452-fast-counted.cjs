"use strict";
const assert=require("node:assert/strict");
const crypto=require("node:crypto");
const {step,start}=require("./h452-frontier-big.cjs");
const is=(r,i,t,n)=>r[i]?.[0]===t&&(n==null||r[i][1]===n);
const expand=ws=>ws.flatMap(w=>[["O",2n],["W",w]]);
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
// Exact macro entry and output shape from CorePlan.run/corePlanOfBudget.
// The optional weighted time is arithmetic for the executable model;
// it is not a kernel-certified primitive-step count.
// fFourRepeat: one batch spends 6 per loop at the first interior
// right word, with the charge quadrupling deeper in the list.
function skipFFour(s,rem=null,weightTime=true){
 const {q,l,r}=s;
 if(q!==5||!is(l,0,"O",1n)||!is(l,1,"W",4n)||!is(l,2,"Z",1n)||
    !is(l,3,"W")||l[3][1]<3n||l[3][1]%2n===0n||
    !is(r,0,"Z",1n)||!is(r,1,"O",1n)||r.length<5||r.length%2!==1)return null;
 const n=(r.length-1)/2, stride=27n*4n**BigInt(n);
 const ws=[];
 let times=(l[3][1]-1n)/2n, charge=6n, weighted=0n,delta=0n;
 if(rem!==null&&rem/stride<times)times=rem/stride;
 for(let i=2;i<r.length;i+=2){
    if(!is(r,i,"W")||(i+1<r.length&&!is(r,i+1,"O",2n)))return null;
    const w=r[i][1], end=i===r.length-1?1n:-1n;
    if(w%2n!==0n||w<2n)return null;
    if(end<0n&&(w-2n)/charge<times)times=(w-2n)/charge;
    ws.push([w,end*charge]);
    if(weightTime){const weight=11n*charge;weighted+=weight*w;delta+=weight*end*charge;}
    charge*=4n;
 }
 if(times===0n)return null;
 if(weightTime){
  const power=4n**BigInt(n-2);
  weighted+=(44352n*power*power+12840n*power+618n)/15n;
 }
 const out=ws.map(([w,x])=>w+times*x);
 return {ms:stride*times,k:weightTime?times*weighted+delta*times*(times-1n)/2n:null,q:5,mw:n,ffour:true,
   l:[...l.slice(0,3),["W",l[3][1]-2n*times],...l.slice(4)],
   r:[["Z",1n],["O",1n],["W",out[0]],...expand(out.slice(1))]};
}

// aOneRepeat/aTwoRepeat: positive even left fuel and exactly one or two
// even right words. Clock increments below are model weights only.
function skipAPacket(s,rem=null,weightTime=true){
 const {q,l,r}=s;
 if(q!==0||!is(l,0,"O",1n)||!is(l,1,"Z",1n)||!is(l,2,"W",2n)||
    !is(l,3,"O",2n)||!is(l,4,"W",1n)||!is(l,5,"Z",1n)||!is(l,6,"W")||
    l[6][1]<4n||l[6][1]%2n||!is(r,0,"W")||r[0][1]<2n||r[0][1]%2n)return null;
 const two=r.length===3&&is(r,1,"O",2n)&&is(r,2,"W")&&r[2][1]>=2n&&r[2][1]%2n===0n;
 if(!two&&r.length!==1)return null;
 const stride=two?432n:108n, b=r[0][1], c=two?r[2][1]:0n;
 let times=(l[6][1]-2n)/2n;
 if(two&&(b-2n)/6n<times)times=(b-2n)/6n;
 if(rem!==null&&rem/stride<times)times=rem/stride;
 if(times===0n)return null;
 const k0=weightTime?(two?66n*b+264n*c+3788n:66n*b+374n):0n;
 const delta=two?5940n:396n;
 return {ms:stride*times,k:weightTime?times*k0+delta*times*(times-1n)/2n:null,q:0,apacket:true,mw:two?2:1,
   l:[...l.slice(0,6),["W",l[6][1]-2n*times],...l.slice(7)],
   r:two?[["W",b-6n*times],["O",2n],["W",c+24n*times]]:[["W",b+6n*times]]};
}

// aOddRepeat: transfer two units of odd left fuel per 108 counts.
function skipAOdd(s,rem=null,weightTime=true){
 const {q,l,r}=s;
 if(q!==0||!is(l,0,"O",1n)||!is(l,1,"W",3n)||!is(l,2,"O",2n)||!is(l,3,"W",1n)||
    !is(l,4,"Z",1n)||!is(l,5,"W")||l[5][1]<3n||l[5][1]%2n===0n||
    r.length!==2||!is(r,0,"O",2n)||!is(r,1,"W")||r[1][1]<2n||r[1][1]%2n)return null;
 let times=(l[5][1]-1n)/2n;
 if(rem!==null&&rem/108n<times)times=rem/108n;
 if(!times)return null;
 return {ms:108n*times,k:weightTime?times*(66n*r[1][1]+440n)+198n*times*(times-1n):null,
   q:0,mw:1,aodd:true,l:[...l.slice(0,5),["W",l[5][1]-2n*times],...l.slice(6)],
   r:[r[0],["W",r[1][1]+6n*times]]};
}

// Arbitrary-depth A period when the first word stays at least four.
function skipALong(s,rem=null,weightTime=true){
 const {q,l,r}=s;
 if(q!==0||!is(l,0,"O",1n)||!is(l,1,"Z",1n)||!is(l,2,"W",2n)||!is(l,3,"O",2n)||
    !is(l,4,"W",1n)||!is(l,5,"Z",1n)||!is(l,6,"W")||l[6][1]<4n||l[6][1]%2n||
    r.length<5||r.length%2!==1||!is(r,0,"W")||r[0][1]<10n)return null;
 const n=(r.length+1)/2,stride=27n*4n**BigInt(n);
 const ws=[];
 let times=(l[6][1]-2n)/2n,charge=6n,weighted=0n,delta=0n;
 if(rem!==null&&rem/stride<times)times=rem/stride;
 for(let i=0;i<r.length;i+=2){
    if(!is(r,i,"W")||(i+1<r.length&&!is(r,i+1,"O",2n)))return null;
    const w=r[i][1], end=i===r.length-1?1n:-1n;
    if(w%2n!==0n||w<2n)return null;
    const min=i===0?4n:2n;
    if(end<0n&&(w-min)/charge<times)times=(w-min)/charge;
    ws.push([w,end*charge]);
    if(weightTime){const weight=11n*charge;weighted+=weight*w;delta+=weight*end*charge;}
    charge*=4n;
 }
 if(times===0n)return null;
 if(weightTime){
  const power=4n**BigInt(n-2);
  weighted+=(44352n*power*power+12840n*power-372n)/15n;
 }
 const out=ws.map(([w,x])=>w+times*x);
 return {ms:stride*times,k:weightTime?times*weighted+delta*times*(times-1n)/2n:null,q:0,mw:n,along:true,
   l:[...l.slice(0,6),["W",l[6][1]-2n*times],...l.slice(7)],
   r:[["W",out[0]],...expand(out.slice(1))]};
}

function skip(s,rem=null,allowF4=true,weightTime=true){
 const {q,l,r}=s;
 if(q===0)return allowF4?(skipAPacket(s,rem,weightTime)??skipAOdd(s,rem,weightTime)??skipALong(s,rem,weightTime)):null;
 if(q===5)return allowF4?skipFFour(s,rem,weightTime):null;
 if(q!==1||!is(l,0,"O",3n)||!is(l,1,"W")||
    !is(r,0,"O",1n)||!is(r,1,"Z",1n)||!is(r,2,"O",1n)||r.length%2!==0)return null;
 const tall=l[1][1]>=3n;
 const short=pureShort(l);
 if(!tall&&!short)return null;
 const n=(r.length-2)/2, ms=(tall?18n:9n)*(4n**BigInt(n))-(tall?19n:13n);
 const widths=[];
 let charge=tall?4n:2n,weighted=0n;
 for(let i=3;i<r.length;i+=2){
   if(!is(r,i,"W")||(i+1<r.length&&!is(r,i+1,"O",2n)))return null;
   const w=r[i][1], end=i===r.length-1;
   if(w%2n!==0n||w<(end?2n:charge+2n))return null;
   widths.push(w+(end?charge:-charge)+(i===3?1n:0n));
   if(weightTime)weighted+=11n*charge*w;
   charge*=4n;
 }
 if(weightTime){
  const power=4n**BigInt(n-1);
  weighted+=tall?(1232n*power*power+2140n*power-552n)/15n:
     (308n*power*power+1070n*power-508n)/15n;
 }
 const outL=tall?[["O",2n],["W",l[1][1]-1n],...l.slice(2)]:
    [["O",2n],["W",l[3][1]+1n],...l.slice(4)];
 return {ms,k:weightTime?weighted:null,q:1,l:outL,r:[["W",widths[0]],...expand(widths.slice(1))]};
}
// Same macro duration and configuration; k is null, not a primitive clock.
const skipCountOnly=(s,rem=null,allowF4=true)=>skip(s,rem,allowF4,false);
function pureShort(l){return is(l,1,"W",1n)&&is(l,2,"Z",1n)&&is(l,3,"W");}
function hash(s){return crypto.createHash('sha256').update(ser([s.q,s.l,s.r])).digest('hex');}
function run(limit,use,msBudget=Infinity,checkpoint=null){
 let s=checkpoint?.s??start(),i=checkpoint?.i??0n,nSkip=0,fourBatches=0,
     saved=0n,maxSkip=0n,maxWords=0,clock=checkpoint?.clock??1n,iterations=0;
 const t0=Date.now();
 for(;i<limit;){
   const jump=use?skip(s,limit-i,use!=="cores"):null;
   if(jump&&jump.ms<=limit-i){i+=jump.ms;s=jump;nSkip++;if(jump.ffour)fourBatches++;saved+=jump.ms-1n;if(jump.ms>maxSkip)maxSkip=jump.ms;maxWords=Math.max(maxWords,jump.mw??((jump.r.length+1)/2));}
   else{
     const u=step(s);
     if(!u)return {i,stopped:true,iterations,nSkip,fourBatches,saved,maxSkip,maxWords,clock,s};
     s=u;i++;
   }
   clock+=s.k;
   if((++iterations%65536===0)&&Date.now()-t0>=msBudget)break;
 }
 return {i,stopped:false,iterations,nSkip,fourBatches,saved,maxSkip,maxWords,clock,hash:hash(s),s};
}
function crosscheck(n){
 const exact=run(n,false),fast=run(n,true);
 assert.deepEqual([exact.i,exact.stopped,exact.hash,exact.clock],[fast.i,fast.stopped,fast.hash,fast.clock]);
 const number=require("./h452-frontier.cjs");
 let s=number.start(),t=1;
 for(let i=0n;i<n;i++){s=number.step(s);assert(s);t+=s.k;}
 assert(Number.isSafeInteger(t));
 assert.equal(BigInt(t),fast.clock);
 assert.deepEqual([s.q,s.l,s.r],[fast.s.q,...[fast.s.l,fast.s.r].map(a=>a.map(([k,w])=>[k,Number(w)]))]);
 return {checkpoint:n,...Object.fromEntries(Object.entries(fast).filter(([k])=>k!=="s"))};
}
if(require.main===module){
 if(process.argv[2]==="check"){
   for(const n of [100n,10000n,1000000n]) console.log(ser(crosscheck(n)));
 } else {
   const out=run(BigInt(process.argv[2]??"1000000000"),true,Number(process.argv[3]??30000));
   // The whole configuration is included so the counted scan can resume.
   console.log(ser(out));
 }
}
module.exports={skip,skipCountOnly,skipAPacket,skipAOdd,skipALong,run,crosscheck};
