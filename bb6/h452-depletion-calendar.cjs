"use strict";
// Project the ordinary law, then replay its first exceptional input
// as a prepared tape. The projection is not a blank-orbit proof.
const A=require("node:assert/strict");
const {step}=require("./h452-frontier-big.cjs"),{skipCountOnly:skip}=require("./h452-fast-counted.cjs");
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
   r[2][0]==="W"&&r[3][0]==="O"&&r[3][1]===2n&&r[4][0]==="W"&&r[4][1]===10n&&
   l.length>=5&&l.length%2===1&&l.at(-1)[0]==="O"&&l.at(-1)[1]===2n&&
   l.at(-2)[1]===2n&&l.slice(2,-1).every(([tag,v],i)=>
     i%2===0?tag==="Z"&&v===2n:tag==="W"&&v>=2n&&v%2n===0n);
}
function stepUp(s,cap=null){
 const j=skip(s,cap);
 if(j&&(!cap||j.ms<=cap))return [j,j.ms];
 const q=step(s);A(q,"no literal macro successor");return [q,1n];
}
// A resumed run starts from an explicit prepared return, never from a
// claimed blank checkpoint. Indices continue from the ledger row.
const fs=require("node:fs");
let N, ws, firstIndex=0;
if(process.env.H452_RESUME_LEDGER) {
 const rows=fs.readFileSync(process.env.H452_RESUME_LEDGER,"utf8").trim().split("\n").map(JSON.parse);
 const last=rows.at(-1);
 A(Number.isSafeInteger(last.index)&&last.index>=0);
 N=BigInt(last.afterScale);
 ws=last.after.map(BigInt);
 firstIndex=last.index+1;
 A.equal(N,4n**BigInt(ws.length+1));
 A(d2(mode4(ws,{w:[2n,N,10n]})));
} else {
 N=2n**390n;
 let s={q:cfg.s.q,l:L(cfg.s.l),r:L(cfg.s.r)}, i=BigInt(cfg.i);
 let j=0;
 for(;j<1000000&&!(d2(s)&&s.r[2][1]===N);j++){
  const [q,t]=stepUp(s);s=q;i+=t;
 }
 A(j<1000000);
 A.equal(i,25207197052106189709180242229826276070116932719844646713139913015605775028984711505388608662906128765040854412765495920654n);
 ws=w(s);
 A.equal(ws.length,194);
}

const rev=(width,threshold,charge)=>width<threshold?0n:charge===0n?null:(width-threshold)/charge+1n;
const newHead=N=>2303n*N/8n+4824759n;
const headDebit=N=>price(N,0)+ordinaryHead(N);
function ordinaryCycle(N,ws){
 const h=ws.length;
 A(ws[0]>=headDebit(N));
 for(let k=1;k+1<h;k++) A(ws[k]>=7n*price(N,k)/2n+2n);
 return [newHead(4n*N),...ws.map((z,k)=>k===0?z+2n-headDebit(N):
   k+1===h?z:z-7n*price(N,k)/2n)];
}
function project(N,ws){
 const original=N,before=ws;
 A(N>=4n*30500218n && N%16n===0n);
 const D=k=>price(N,k);
 const guards=ws.slice(0,-1).flatMap((w,k)=>{
  const d=D(k),charge=7n*d/2n;
  const al=k===0?D(0)+1n:d+2n;
  const full=k===0?headDebit(N):charge+2n;
  const test=k===0?
    (w<bmax(al,full)?0n:1n+rev(w+2n-full,bmax(d+2n,charge+2n),charge)):
    rev(w,bmax(al,full),charge);
  return test===null?[]:[{k,at:test}];
 });
 const one=guards.sort((a,b)=>a.at<b.at?-1:a.at>b.at?1:a.k-b.k)[0]?.at;
 // Fresh head: injected on cycle 1, retires on cycle 2.
 const t=one===undefined||one>281n?281:Number(one);
 for(let c=0;c<t;c++){
  ws=ordinaryCycle(N,ws);
  N*=4n;
 }
 // Compare the calendar’s predicted time with the independent
 // one-cycle propagation, and then compare every output word
 // with its closed birth/retirement/aging formula.
 if(t>0){
  const n=BigInt(t);
  A.equal(N,original*4n**n);
  const closed=[newHead(N)];
  for(let birth=t-1;birth>=1;birth--){
   const scale=original*4n**BigInt(birth);
   const debit=price(scale,0),retired=newHead(scale)+2n-headDebit(scale);
   const historical=(2932n*debit+15250106n)/3n;
   A.equal(retired,historical);
   closed.push(retired-BigInt(t-1-birth)*7n*debit/2n);
  }
  closed.push(before[0]+2n-headDebit(original)-(n-1n)*7n*price(original,0)/2n);
  closed.push(...before.slice(1).map((w,k)=>k===before.length-2?w:w-n*7n*price(original,k+1)/2n));
  A.deepEqual(ws,closed);
 }
 const fail=ws.slice(0,-1).flatMap((w,k)=>{
  const d=price(N,k),simple=w<(k===0?d+1n:d+2n);
  const spend=w<(k===0?d+ordinaryHead(N):7n*d/2n+2n);
  return simple||spend?[{k,simple,spend,width:String(w),debit:String(d)}]:[];
 });
 A(fail.length);
 return {N,ws,t,fail};
}
function bmax(a,b){return a>b?a:b;}
function nextDonor(start,maxCalls,cap=null){
 let s=cap?.s??start,t=cap?.t??0n;
 const prior=cap?.k??0;
 for(let k=0;k<maxCalls;k++){
  const g=skip(s);
  const q=g??step(s);
  if(!q)return {event:"macro-model-stop",s,t,k:prior+k};
  t+=(g?g.ms:1n);s=q;
  if(d2(s))return {event:"donor",s,t,k:prior+k+1};
 }
 return {event:"cap",s,t,k:prior+maxCalls};
}
const json=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
// Optional verification of all intervening finite counted-model
// cycles, or of just the selected calendar interval. This still
// uses the counted skip implementation, not a kernel proof.
function verifyInterval(N,ws,c,index){
 let from=mode4(ws,{w:[2n,N,10n]});
 for(let j=0;j<c.t;j++){
  const out=nextDonor(from,3000000);
  A.equal(out.event,"donor");
  const widthCount=BigInt(ws.length);
  ws=ordinaryCycle(N,ws);
  A.equal(out.t,(450n+29538n)*N+(24n+60n)*widthCount+137246492n+4438n);
  N*=4n;
  const want=mode4(ws,{w:[2n,N,10n]});
  A.deepEqual({q:out.s.q,l:out.s.l,r:out.s.r},want);
  from=want;
  if((j+1)%10===0||j+1===c.t)console.log(json({index,event:"ordinary-counted-check",cycle:j+1,of:c.t}));
 }
 A.equal(N,c.N);
 A.deepEqual(ws,c.ws);
}
const hashes=new Map();
const sha=s=>require("node:crypto").createHash("sha256").update(json(s)).digest("hex");
const limit=Number(process.argv[2]??7);
const calls=Number(process.env.H452_EVENT_CALLS??3000000);
A(Number.isSafeInteger(calls)&&calls>0);
const checkpoint=process.env.H452_RESUME_CAP?
 JSON.parse(fs.readFileSync(process.env.H452_RESUME_CAP,"utf8")):null;
A(!checkpoint||checkpoint.index===firstIndex,"cap does not belong to next ledger row");
function restoreCap(raw,index,seedSha){
 if(!raw||index!==raw.index)return null;
 A.equal(raw.event,"cap");
 A.equal(raw.seedSha,seedSha);
 A.equal(raw.stateSha,sha([raw.s,raw.t,raw.k]));
 A(Number.isSafeInteger(raw.k)&&raw.k>0&&raw.k+calls<=Number.MAX_SAFE_INTEGER);
 A(typeof raw.t==="string"&&/^\d+$/.test(raw.t)&&BigInt(raw.t)>=BigInt(raw.k));
 A(!d2({q:raw.s.q,l:L(raw.s.l),r:L(raw.s.r)}),"checkpoint already at a donor");
 return {s:{q:raw.s.q,l:L(raw.s.l),r:L(raw.s.r)},t:BigInt(raw.t),k:raw.k};
}
for(let index=firstIndex;index<limit;index++){
 const c=project(N,ws), exp=c.N.toString(2).length-1;
 if(index===0){
  A.equal(c.t,129);A.equal(exp,648);A.equal(c.ws.length,323);
  A.deepEqual(c.fail.map(v=>v.k),[280]);
 }
 A.equal(c.N & (c.N-1n),0n);
 console.log(json({index,cycles:c.t,exp,words:c.ws.length,fail:c.fail}));
 if(process.env.H452_VERIFY_INTERVAL==="all"||(process.env.H452_VERIFY_INTERVAL??"").split(",").includes(String(index)))
  verifyInterval(N,ws,c,index);
 const start=mode4(c.ws,{w:[2n,c.N,10n]});
 const h=sha(start);
 if(hashes.has(h)&&json(hashes.get(h).start)===json(start)){
  console.log(json({index,event:"exact-configuration-repeat-across-projections",earlier:hashes.get(h).index,h}));
  break;
 }
 hashes.set(h,{index,start});
 const cap=restoreCap(checkpoint,index,h);
 if(cap)console.log(json({index,event:"resumed-model-cap",priorCalls:cap.k,seedSha:h}));
 const q=nextDonor(start,calls,cap);
 if(q.event!=="donor"){
  console.log(json({index,event:q.event,calls:q.k,relativeTime:q.t}));
  if(process.env.H452_STOP_FILE)
   fs.writeFileSync(process.env.H452_STOP_FILE,json({...q,index,seedSha:h,stateSha:sha([q.s,q.t,q.k])}));
  break;
 }
 if(process.env.H452_PACKET_LEDGER){
  require("node:fs").appendFileSync(process.env.H452_PACKET_LEDGER,
    json({index,beforeScale:c.N,before:c.ws,afterScale:q.s.r[2][1],after:w(q.s),relativeTime:q.t})+"\n");
 }
 ws=w(q.s);
 A.deepEqual({q:q.s.q,l:q.s.l,r:q.s.r},mode4(ws,{w:[2n,q.s.r[2][1],10n]}));
 N=q.s.r[2][1];
 const afterExp=N.toString(2).length-1;
 const expected=[[652,325],[658,328],[786,392],[1080,539],[1080,539],[1090,544],[1084,541],
   [1094,546],[1278,638],[1600,799],[2166,1082]][index];
 if(expected)A.deepEqual([afterExp,ws.length],expected);
 const mass=v=>v.reduce((x,y)=>x+y,0n);
 console.log(json({index,event:"counted-return",exp:afterExp,deltaExp:afterExp-exp,words:ws.length,
  leftWordMassChange:String(mass(ws)-mass(c.ws)).startsWith("-")?"decreased":mass(ws)===mass(c.ws)?"same":"increased",
  calls:q.k,relativeTime:q.t,sha256:sha(mode4(ws,{w:[2n,N,10n]}))}));
}
