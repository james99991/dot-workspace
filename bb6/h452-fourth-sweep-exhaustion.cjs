"use strict";
// Project the ordinary law, then replay its first exceptional input
// as a prepared tape. The projection is not a blank-orbit proof.
const A=require("node:assert/strict");
const {step}=require("./h452-frontier-big.cjs"),{skip}=require("./h452-fast-counted.cjs");
const cfg=require("./H452Checkpoint-6.994e120-macro.json");
const L=v=>v.map(([t,w])=>[t,BigInt(w)]);
const O=x=>["O",x],W=x=>["W",x],Z=x=>["Z",x];
const price=(N,j)=>N/4n**BigInt(j+1);
const ordinaryHead=N=>(1039n*N/8n-775823n)/3n;
function mode4(ws,R={w:[]}){
 return {q:4,l:[O(3n),W(ws[0]),...ws.slice(1).flatMap(w=>[Z(2n),W(w)]),O(2n)],
   r:[W(R.w[0]),...R.w.slice(1).flatMap(w=>[O(2n),W(w)])]};
}
const w=s=>s.l.filter(([k])=>k==="W").map(([,v])=>v);
function d2(s){
 const {q,l,r}=s;
 return q===4&&l[0]?.[0]==="O"&&l[0][1]===3n&&l[1]?.[0]==="W"&&l[1][1]>=3n&&
   r.length===5&&r[0][0]==="W"&&r[0][1]===2n&&r[1][0]==="O"&&r[1][1]===2n&&
   r[2][0]==="W"&&r[3][0]==="O"&&r[3][1]===2n&&r[4][0]==="W"&&r[4][1]===10n;
}
function stepUp(s,cap=null){
 const j=skip(s,cap);
 if(j&&(!cap||j.ms<=cap))return [j,j.ms];
 const q=step(s);A(q,"no literal macro successor");return [q,1n];
}
let N=2n**390n, s={q:cfg.s.q,l:L(cfg.s.l),r:L(cfg.s.r)}, i=BigInt(cfg.i);
let j=0;
for(;j<1000000&&!((d2(s))&&s.r[2][1]===N);j++){
 const [q,t]=stepUp(s);s=q;i+=t;
}
A(j<1000000);
A.equal(i,25207197052106189709180242229826276070116932719844646713139913015605775028984711505388608662906128765040854412765495920654n);
let ws=w(s);
A.equal(ws.length,194);
for(let k=0;k<129;k++){
 const h=ws.length;
 A(ws[0]>=price(N,0)+ordinaryHead(N));
 for(let d=1;d<h-1;d++)A(ws[d]>=7n*price(N,d)/2n+2n);
 ws=[2303n*N/2n+4824759n,...ws.map((z,d)=>d===0?z+2n-price(N,0)-ordinaryHead(N):
     d===h-1?z:z-7n*price(N,d)/2n)];
 N*=4n;
}
A.equal(N,2n**648n);
A.equal(ws.length,323);
const fail=ws.map((v,k)=>[v,k]).filter(([v,k])=>k<ws.length-1&&v<price(N,k)+(k===0?1n:2n));
A.deepEqual(fail,[[64476043712780222656079422n,280]]);
A.equal(price(N,280),77371252455336267181195264n);
const base=mode4(ws,{w:[2n,N,10n]});
let elapsed=0n, calls=0;
s=base;
const h=BigInt(ws.length), t3=162n*N+18n*h+2024n, t4=450n*N+24n*h+2096n;
while(elapsed<t3&&calls++<2000000){
 const [q,t]=stepUp(s,t3-elapsed);s=q;elapsed+=t;
}
A.equal(elapsed,t3);A.equal(s.q,1);
const w3=w(s);
A.equal(w3[w3.length-ws.length+280],6447604371278022270182974n);
while(elapsed<t4&&calls++<2000000){
 const [q,t]=stepUp(s,t4-elapsed);s=q;elapsed+=t;
}
A.equal(elapsed,t4);A.equal(s.q,0);A.equal(s.r.length,382);
while(!d2(s)&&calls++<3000000){
 const [q,t]=stepUp(s);s=q;elapsed+=t;
}
A(calls<3000000);
A.equal(elapsed,114453166336602113748008151644072059726729176965625652869844848389681058391739206639250650531260885070224709533371528616446677134117022732874858163047096464408684732986040146714646066052508641383078638n);
A.equal(s.r[2][1],16n*N);
const v=w(s);
A.equal(v.length,325);
for(let k=1;k<=279;k++)A.equal(v[k+3],ws[k]-2n*price(N,k)-15250102n*4n**BigInt(279-k));
for(let k=282;k<=321;k++)A.equal(v[k+2],ws[k]-11n*price(N,k)/2n);
console.log("H452: reproduced the projected D2 fourth-sweep failure and its prepared D2(16N) recovery");
const nextN=16n*N,h2=BigInt(v.length);
A(v[0]%2n===1n && v[0]>=price(nextN,0)+1n);
for(let k=1;k+1<v.length;k++)A(v[k]%2n===0n && v[k]>=price(nextN,k)+2n);
A.equal(v.at(-1),2n);
const nextAt=450n*nextN+24n*h2+4438n;
let dt=0n, nextCalls=0;
while(dt<nextAt&&nextCalls++<2000000){
 const [q,t]=stepUp(s,nextAt-dt);s=q;dt+=t;
}
A.equal(dt,nextAt);
const expected=mode4(v.map((z,k)=>k===v.length-1?z:z-price(nextN,k)+(k===0?2n:0n)),
 {w:[2n,2n*nextN-26n,98n,16n*nextN-30n,130n]});
A.deepEqual([s.q,s.l,s.r],[expected.q,expected.l,expected.r]);
console.log("H452: the recovered donor's next first arc matches the proved ordinary arc exactly");
const agedPath=require("./h452-aged-fourth-replay.cjs").verifyAgedPath;
agedPath(ws.slice(0,-1),N,280);
console.log("H452: the projected 323-word input matches the exact aged tall descent and F split");
// Check the entire fitted exceptional return, rather than only
// the two inherited runs. This is a finite counted-model test.
function fittedReturn(start,w,N,j){
 const D=price(N,j),Q=N/D,h=BigInt(w.length);
 const target=97992n*N+5390246999482464672n*Q+132n*h-6240339086238n;
 const want=[3284n*N+221293577722636440n*Q-256193631229n,
   330n*N-21654799958943270n*Q+25069961384n,N-7625051n*Q/2n-22n];
 for(let k=0;k<w.length;k++){
  if(k===j)continue;
  const debit=k===0?N/2n+7625051n*Q/8n-5n:
    k<j?2n*price(N,k)+15250102n*4n**BigInt(j-1-k):
    k===j+1?11n*D/8n-2n:k+1===w.length?0n:11n*price(N,k)/2n;
  want.push(w[k]-debit);
 }
 let s=start,t=0n,calls=0;
 while(t<target&&calls++<3000000){
  const a=skip(s,target-t);
  const [next,dt]=a&&a.ms<=target-t?[a,a.ms]:[step(s),1n];
  A(next,"halt prior to fitted timestamp");s=next;t+=dt;
 }
 A.equal(t,target);
 const ref=mode4(want,{w:[2n,16n*N,10n]});
 const match=(s.q===ref.q&&
   s.l.length===ref.l.length&&s.r.length===ref.r.length&&
   s.l.every(([k,v],i)=>k===ref.l[i][0]&&v===ref.l[i][1])&&
   s.r.every(([k,v],i)=>k===ref.r[i][0]&&v===ref.r[i][1]));
 return {match,s,nonpositive:want.filter(x=>x<=0n).length};
}
A(fittedReturn(base,ws,N,280).match);
for(const [size,index] of [[31,7],[48,18],[65,24]]){
 const clock=4n**BigInt(size+1),debit=price(clock,index);
 for(const high of size===31?[true,false]:[true]){
  const words=Array.from({length:size-1},(_,i)=>
   (high?7n*price(clock,i):7n*price(clock,i)/2n)+2n);
  words[0]+=2n*clock-1n;
  words[index]=(5n*debit/2n+15250106n)/3n;
  agedPath(words,clock,index);
  words.push(2n);
  const witness=fittedReturn(mode4(words,{w:[2n,clock,10n]}),words,clock,index);
  A.equal(witness.match,high);
  if(!high){
   A(witness.nonpositive>0);
   A.equal(witness.s.q,1);
   A.deepEqual(witness.s.r,[]);
  }
 }
}
console.log("H452: checked the entire fitted D2(16N) return and a low-reserve counterexample");
if (process.env.H452_PRINT_AGED_INPUT === "1")
 console.log(JSON.stringify({N:String(N),j:280,ws:ws.slice(0,-1).map(String)}));
