"use strict";
// Exact cycle exit at the clean boundaries of the F368 polynomial grammar.
// Run: node bb6/f368-cycle-quotient.cjs bb6
const A=require("node:assert/strict"),path=require("node:path");
const base=path.resolve(process.argv[2]??".");
const f=require(path.join(base,"f368-replay.cjs"));
const x=require(path.join(base,"f368-x-preimage.cjs"));
const degree=p=>p===0n?-1:p.toString(2).length-1;
const shift=(p,n)=>p<<BigInt(n);
const bit=n=>shift(1n,n);
const mask=n=>bit(n)-1n;
function val(p){A(p>0n);return degree(p&(-p));}
function timesZPower(p,n){
 for(let j=1;n>0;j*=2,n=Math.floor(n/2)) if(n%2) p^=shift(p,j);
 return p;
}
function multiply(a,b){
 let c=0n;
 for(;b;b&=b-1n)c^=shift(a,val(b));
 return c;
}
function divideExact(a,b){
 const db=degree(b);A(db>=0);
 let q=0n;
 for(let da;(da=degree(a))>=db;){
  const k=da-db;
  a^=shift(b,k);q^=bit(k);
 }
 A.equal(a,0n);
 return q;
}
function period(edges) {
 A(edges.length>0&&edges[0].source===edges.at(-1).target);
 let E=0,N=0,B=0n;
 for(let i=0;i<edges.length;i++){
  const e=edges[i];
  if(i)A.equal(edges[i-1].target,e.source);
  A(e.e>=e.r+1);
  B=timesZPower(B,e.e)^shift(timesZPower(1n,e.e)^shift(x.changeBasis(e.L),1),N+e.r);
  E+=e.e;N+=e.r+1;
 }
 A(E>N,"cycle must grow in degree");
 return {E,N,B,D:timesZPower(1n,E)^bit(N)};
}
const code=w=>[...w].reduce((x,t)=>(x<<1n)^BigInt(t==="V"),0n);
function phaseEdge(source,pending){
 const q=f.norm(pending,source);
 if(!q)return null;
 const n=q.lead.length,b=Number(!pending),e=n+b;
 const L=shift(x.changeBasis(code(q.lead)),1)^(b?timesZPower(1n,n):0n);
 A(e>=1);
 if(e===1){
  if(pending){
   A.equal(q.lead,"U");
   A(!q.suffix.startsWith("b")||source.startsWith("b"));
  }else{
   A(source.startsWith("b")&&q.suffix.startsWith("C"));
  }
 }
 return {source,target:q.suffix,pending,e,L};
}
function phasePeriod(edges){
 A(edges.length>0&&edges[0].source===edges.at(-1).target);
 let E=0,N=0,B=0n;
 for(let i=0;i<edges.length;i++){
  const t=edges[i];
  if(i)A.equal(edges[i-1].target,t.source);
  B=timesZPower(B,t.e)^shift(t.L,N);
  E+=t.e;N++;
 }
 return {E,N,B,D:timesZPower(1n,E)^bit(N)};
}
function skip(P,{E,N,B,D}){
 const R=multiply(P,D)^B;
 A(R!==0n,"rank-increasing circuit cannot fix a nonzero polynomial");
 const v=val(R), repeats=Math.floor(v/N);
 const next=divideExact(timesZPower(R>>BigInt(repeats*N),repeats*E)^B,D);
 return {repeats,next,v};
}
// Unique matching formal input at any precision, via a triangular recurrence.
function fixedPrefix({B,D},precision){
 let p=0n;
 A.equal(D&1n,1n);
 for(let i=0;i<precision;i++){
  if(((p^B)&bit(i))!==0n){p^=shift(D,i);}
 }
 return divideExact(p,D)&mask(precision);
}
function mismatch(v,edges,N){
 let error=v%N;
 for(let i=0;i<edges.length;i++){
  const r=edges[i].r;
  if(error<=r)return {i,valuation:error<r?error:null,strictlyAbove:error===r?r:null};
  error-=r+1;
 }
 throw new Error("No mismatch after cycle exit");
}
function trace(P,s,edges){
 let calls=0;
 for(const e of edges){
  A.equal(s,e.source);
  // Failure here is the first wrong valuation, not a decision for the machine.
  if(val(x.changeBasis(P))!==e.r)return null;
  for(let i=0;i<=e.r;i++){
   const t=f.polyStep(P,s);A(t&&t.pending===(i<e.r));
   P=t.P;s=t.suffix;calls++;
  }
  A.equal(s,e.target);
 }
 return {P,s,calls};
}
function phaseAudit(){
 const queue=[{s:"",edges:[],states:[""]}],seen=new Set([""]),cycles=new Map();
 for(let i=0;i<queue.length&&queue.length<650;i++){
  const {s,edges,states}=queue[i];
  for(const p of [true,false]){
   const e=phaseEdge(s,p);if(!e)continue;
   if(!seen.has(e.target)){
    seen.add(e.target);
    queue.push({s:e.target,edges:[...edges,e],states:[...states,e.target]});
   }
   const k=states.indexOf(e.target);
   if(k<0)continue;
   const C=[...edges.slice(k),e],id=C.map(v=>v.source+":"+v.pending).join("|");
   cycles.set(id,C);
  }
 }
 let samples=0,steps=0,maxRepeat=0,wrongGuard=0;
 const histogram={};
 for(const edges of cycles.values()){
  const info=phasePeriod(edges);
  histogram[edges.length]=(histogram[edges.length]??0)+1;
  for(const m of (edges.length<=2?[0,1,3,7,83]:[0,1,3,7])){
   for(const at of [0,info.N-1]){
    const i=info.N*m+at;
    const P=fixedPrefix(info,i+1)^bit(i)^bit(i+2);
    const t=skip(P,info);
    A.equal(t.repeats,m);
    let p=x.changeBasis(P),s=edges[0].source;
    const evolve=e=>{
     A.equal(e.source,s);
     const S=f.polyStep(p,s);
     A(S&&S.pending===e.pending&&S.suffix===e.target);
     const px=x.changeBasis(p),q=x.changeBasis(S.P);
     A.equal(shift(q,1),timesZPower(px,e.e)^e.L);
     A.equal(degree(q)-degree(px),e.e-1);
     if(e.e===1&&s.startsWith("b")===S.suffix.startsWith("b")){
      A(e.pending);
      A.equal(val(q)+1,val(px));
     }
     p=S.P;s=S.suffix;steps++;
    };
    for(let k=0;k<m;k++)for(const e of edges)evolve(e);
    A.equal(t.next,x.changeBasis(p));
    for(const e of edges.slice(0,at))evolve(e);
    A.equal(s,edges[at].source);
    A.notEqual(val(x.changeBasis(p))>0,edges[at].pending);
    wrongGuard++;samples++;maxRepeat=Math.max(maxRepeat,m);
   }
  }
 }
 return {circuits:cycles.size,histogram,samples,steps,maxRepeat,wrongGuard};
}
function zeroGrowthAudit(){
 const r=require("./f368-adaptive-suffix.cjs").closureAdaptive(309);
 A.equal(r.roster.length,464);A.equal(r.capped,false);
 let count=0;
 for(const s of r.roster)for(let p=0,t=s,e=0;p<=309;p++){
  const d=f.norm(false,t);
  if(d&&e+d.lead.length===p){
   A(s.startsWith("b")&&d.suffix.startsWith("C"));count++;
  }
  if(p===309)break;
  const u=f.norm(true,t);A(u&&/^U+$/.test(u.lead));t=u.suffix;e+=u.lead.length;
 }
 A.equal(count,2170);
 return count;
}
function selfTest(){
 const queue=[{s:"",edges:[],states:[""]}],seen=new Set([""]),cycles=new Map();
 for(let i=0;i<queue.length&&queue.length<500;i++){
  const {s,edges,states}=queue[i];
  for(let r=0;r<=13;r++){
   const e=x.edge(s,r);
   if(!seen.has(e.target)){
    seen.add(e.target);
    queue.push({s:e.target,edges:[...edges,e],states:[...states,e.target]});
   }
   const k=states.indexOf(e.target);
   if(k<0)continue;
   const C=[...edges.slice(k),e],id=C.map(v=>v.source+":"+v.r).join("|");
   cycles.set(id,C);
  }
 }
 let broad=0,exact=0,positive=0,literal=0,maxPeriod=0,maxJump=0,callsSkipped=0;
 const histogram={};
 for(const edges of cycles.values()){
  const info=period(edges),s0=edges[0].source;
  maxPeriod=Math.max(maxPeriod,edges.length);
  histogram[edges.length]=(histogram[edges.length]??0)+1;
  for(const m of [0,1,2,5,11]){
   // The bit at mN is the first mismatch, so the exact count is m.
   const mid=info.N*m,p=fixedPrefix(info,mid+1)^bit(mid);
   const v=val(multiply(p,info.D)^info.B);A.equal(v,mid);
   for(const H of [0n,3n]){
    const P=p^shift(H,mid+1);
    // F368 boundaries require nonzero P.
    if(P===0n)continue;
    const t=skip(P,info);
    A.equal(t.repeats,m);
    let g={P:x.changeBasis(P),s:s0},calls=0;
    for(let i=0;i<m;i++){
     g=trace(g.P,g.s,edges);A(g);calls+=g.calls;
    }
    A.equal(t.next,x.changeBasis(g.P));
    A.equal(trace(g.P,g.s,edges),null);
    const err=mismatch(t.v,edges,info.N);
    for(const e of edges.slice(0,err.i))g=trace(g.P,g.s,[e]);
    const actual=val(x.changeBasis(g.P));
    if(err.valuation!==null)A.equal(actual,err.valuation);
    else A(actual>err.strictlyAbove);
    if(m){
     positive++;
     A.equal(degree(t.next)-degree(P),m*(info.E-info.N));
    }
    maxJump=Math.max(maxJump,m);
    callsSkipped+=calls;exact++;
   }
  }
  for(const P of [1n,2n,3n,11n,87n,1027n]){
   const t=skip(P,info);
   let g={P:x.changeBasis(P),s:s0},m=0;
   while(true){
    const next=trace(g.P,g.s,edges);
    if(!next)break;
    g=next;m++;
   }
   A.equal(t.repeats,m);A.equal(t.next,x.changeBasis(g.P));broad++;
  }
  if(literal<8&&info.N<15){
   const m=3,n=info.N*m,P=x.changeBasis(fixedPrefix(info,n+1)^bit(n)^bit(n+2));
   const target=skip(x.changeBasis(P),info);
   A.equal(target.repeats,m);
   const tape=f.prepare(P,s0),start=degree(P);
   const j=edges.flatMap(e=>[...Array(e.r).fill(true),false]);
   let p=P,s=s0;
   for(let i=0;i<m*j.length;i++){
    const T=f.polyStep(p,s);
    A(T&&T.pending===j[i%j.length]);
    const deadline=tape.ticks+500000;
    do {A(f.transition(tape));A(tape.ticks<deadline);}
    while(!f.atTape(tape,T.P,T.suffix));
    p=T.P;s=T.suffix;
   }
   A.equal(x.changeBasis(p),target.next);A(degree(p)>start);A.equal(s,s0);literal++;
  }
 }
 console.log(JSON.stringify({grammar:"F368 exact cycle exit, not a blank-tape verdict",
  circuits:cycles.size,histogram,maxPeriod,exact,broad,positive,literal,maxJump,normalizedCallsChecked:callsSkipped}));
 console.log(JSON.stringify({normalizedPhaseCircuits:phaseAudit()}));
 console.log(JSON.stringify({zeroGainThrough309:zeroGrowthAudit()}));
}
if(require.main===module)selfTest();
module.exports={period,phaseEdge,phasePeriod,skip,mismatch};
