"use strict";
// Capped-model obstruction, with literal checks of prepared halting aliases.
// No prepared tape here is the blank tape.
const assert=require("node:assert/strict");
const crypto=require("node:crypto");
const f=require("./f368-replay.cjs"), x=require("./f368-x-preimage.cjs");
const mask=k=>(1n<<BigInt(k))-1n;
const degree=P=>P.toString(2).length-1;
const hash=x=>crypto.createHash("sha256").update(x).digest("hex");
function graph(){
 const {roster}=f.closure();
 assert.equal(hash(JSON.stringify([...roster].sort())),
    "05e879763d27e9dcca7d2d337830da6b18b28938cceeab2743b562376a976cc5");
 const rev=new Map(roster.map(s=>[s,new Map()]));
 const noGrowFrom=new Set(),noGrowTo=new Set(),fatal=[];
 let count=0,zeroCount=0;
 for(const s of roster){
  let t=s,g=0;
  for(let r=0;r<=303;r++){
   const q=f.norm(false,t);
   if(r<303){
    assert(q&&rev.has(q.suffix));
    if(!rev.get(q.suffix).has(s))rev.get(q.suffix).set(s,r);
    if(g+q.lead.length===0){noGrowFrom.add(s);noGrowTo.add(q.suffix);zeroCount++;}
    count++;
   } else if(!q)fatal.push(s);
   if(r<303){
    const p=f.norm(true,t);assert(p&&/^U+$/.test(p.lead));
    g+=p.lead.length-1;t=p.suffix;
   }
  }
 }
 assert.equal(fatal.length,1);assert.equal(count,138471);assert.equal(zeroCount,2121);
 assert(![...noGrowFrom].some(s=>noGrowTo.has(s)),
   "two consecutive zero-degree-growth blocks");
 const dist=new Map(roster.map(s=>[s,Infinity])), next=new Map(), used=new Set();
 dist.set(fatal[0],0);
 while(used.size<roster.length){
  let t=null;
  for(const [s,v] of dist)if(!used.has(s)&&(t===null||v<dist.get(t)))t=s;
  assert(t!==null&&Number.isFinite(dist.get(t)));
  used.add(t);
  for(const [s,r] of rev.get(t)){
   const d=dist.get(t)+r+1;if(d>=dist.get(s))continue;
   dist.set(s,d);next.set(s,{next:t,r});
  }
 }
 assert.equal(Math.max(...dist.values()),228);
 return {roster,zeroCount,count,next,fatal:fatal[0]};
}
function block(a){
 let {P,s}=a,r=0;
 for(;;){
  const u=f.polyStep(P,s);
  assert(u,"failure on counted authentic-prefix sample");
  P=u.P;
  if(!u.pending){
   const e=x.edge(a.s,r);
   assert.equal(u.suffix,e.target);
   assert.equal(degree(P)-degree(a.P),e.e-r-1);
   return {P,s:u.suffix,r,e};
  }
  assert(++r<=302,"sample exceeded cap");
  s=u.suffix;
 }
}
function inverseZPower(q,zBits,m){
 const M=mask(m);
 for(let e=zBits,j=1;e;e=Math.floor(e/2),j*=2) if(e%2){
  for(let i=j;i<m;i*=2)q=(q^(q<<BigInt(i)))&M;
 }
 return q&M;
}
function verifyTerminal(P,s,path){
 for(const e of path){
  assert.equal(s,e.source);
  for(let i=0;i<=e.r;i++){
   const a=f.polyStep(P,s);assert(a&&a.pending===(i<e.r));
   P=a.P;s=a.suffix;
  }
  assert.equal(s,e.target);
 }
 for(let i=0;i<303;i++){
  const a=f.polyStep(P,s);assert(a&&a.pending);P=a.P;s=a.suffix;
 }
 assert.equal(f.polyStep(P,s),null);
}
function certificate(g,start,k,zBits,highBits,assertWindows){
 const path=[];
 let z=start,n=0;
 while(n<k){z=block(z);n+=z.r+1;path.push(z.e);}
 assert(n<=k+302);
 let t=z.s,extra=0;
 while(g.next.has(t)){
  const r=g.next.get(t);
  path.push(x.edge(t,r.r));t=r.next;extra+=r.r+1;
 }
 assert.equal(t,g.fatal);assert(extra<=228);
 const {bits:m,residue:R}=x.pullback(path,1n<<303n,304);
 assert.equal(m,n+extra+304);
 assert.equal(x.changeBasis(start.P)&mask(k),R&mask(k));
 let aliased=x.changeBasis(R);
 if(assertWindows){
  const d=degree(start.P);
  const delta=(x.changeBasis(start.P)^R)&mask(m);
  const q=x.changeBasis(inverseZPower(delta,zBits,m));
  const correction=q<<BigInt(zBits);
  assert(degree(correction)<m+zBits);
  assert(m+zBits<=d-highBits+1);
  aliased=start.P^correction;
  assert.equal(degree(aliased),d);
  assert.equal(aliased&mask(zBits),start.P&mask(zBits));
  assert.equal(aliased>>BigInt(d-highBits+1),start.P>>BigInt(d-highBits+1));
  assert.notEqual(aliased,start.P);
 }
 assert.equal(x.changeBasis(aliased)&mask(m),R);
 verifyTerminal(aliased,start.s,path);
 return {aliased,m,n,extra,phases:m,suffix:start.s};
}
function literal(P,s,max){
 const t=f.prepare(P,s);
 while(t.ticks<=max&&f.transition(t)){}
 assert(t.ticks<=max&&t.q===3&&t.ones.has(t.head),"expected literal D1");
 return {ticks:t.ticks,head:t.head};
}
const g=graph();
console.log(JSON.stringify({suffixes:g.roster.length,cappedEdges:g.count,zeroGrowthEdges:g.zeroCount,
  consecutiveZeroGrowth:false,maxFatalDonorQueries:228}));
for(const k of [1,8,64,256,1024,4096]){
 const a=certificate(g,{P:1n,s:""},k,0,0,false);
 const report={kind:"blank low-X alias",k,degree:degree(a.aliased),prefix:a.n,extra:a.extra,phases:a.phases};
 if(k===8)report.literal=literal(a.aliased,a.suffix,50000000);
 console.log(JSON.stringify(report));
}
let a={P:1n,s:""},rootQueries=0;
for(const k of [8,64,256,1024]){
 const zBits=k,highBits=k;
 while(degree(a.P)<3*k+834){a=block(a);rootQueries+=1+a.r;}
 const w=certificate(g,a,k,zBits,highBits,true);
 const report={kind:"same-degree and three-window alias",k,degree:degree(a.P),rootQueries,
  suffix:a.s,prefix:w.n,extra:w.extra,phases:w.phases,sourceSHA:hash(a.P.toString(16)),
  aliasSHA:hash(w.aliased.toString(16))};
 if(k===8)report.literal=literal(w.aliased,w.suffix,120000000);
 console.log(JSON.stringify(report));
}
