"use strict";
const check=require("node:assert/strict");
const {graph}=require('./f368-fatal-product-graph.cjs');
const {nfa,determinize,product,complement,image,widen,singleton,directImage}=require('./f368-regular-quotient.cjs');
const {minimize,commonWord,accept,decoder}=require('./f368-outer-preimage.cjs');
const {exactPre}=require('./f368-success-preimage.cjs');
const cap=35000,g=graph();
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const minus=(a,b)=>and(a,complement(b));
const prior=require('./f368-extended-fatal-guard.json');
const j6=require('./f368-separator-j6-candidate.json');
const framed=require('./f368-framed-connector-guard.json');
const domain=minus(minus(g.allow,framed),j6),seed='101#0';
function padded(d){
 const a=nfa(cap),s=a.id();d.t.forEach(()=>a.id());a.edge(s,"0",s);a.edge(s,"",1);
 const e=a.id();a.a[e]=true;a.edge(e,"0",e);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>a.edge(p+1,"01#"[b],q+1));if(d.a[p])a.edge(p+1,"",e);});
 return minimize(determinize(a,[s],cap));
}
function family(r,step,mode,keep){
 const a=nfa(cap),s=a.id(),tail=a.id(),e=a.id(),after=a.id(),zero=a.id(),rev=w=>[...w].reverse().join("");
 a.edge(s,(mode==='anc'?rev('011101'):'')+rev('01'.repeat(r)),tail);
 if(step)a.edge(tail,rev('01'.repeat(step)),tail);
 a.edge(tail,(mode==='anc'?'101#01000100010001':'101'+rev('0101')+rev('011101')+'101#01'),after);
 if(keep){
  for(const b of '01')a.edge(after,b,after);
  a.edge(after,'01',e);
 }else a.edge(after,'',e);
 a.a[e]=true;for(const b of '01')a.edge(e,b,e);
 return minimize(determinize(a,[s],cap));
}

function fast(j,step,pre='0001'){
 const a=nfa(cap),s=a.id(),tail=a.id(),l=a.id(),e=a.id(),rev=w=>[...w].reverse().join("");
 a.edge(s,rev('01'.repeat(j+1)),tail);if(step)a.edge(tail,rev('01'.repeat(step)),tail);
 a.edge(tail,rev('10101101011')+'#0'+pre,l);
 for(const b of '01')a.edge(l,b,l);
 a.edge(l,'01',e);a.a[e]=true;
 for(const b of '01')a.edge(e,b,e);
 return minimize(determinize(a,[s],cap));
}

function directGen(j,step,loopK,loopA,old='101'){
 const a=nfa(cap),s=a.id(),tail=a.id(),data=a.id(),k=a.id(),e=a.id(),rev=w=>[...w].reverse().join("");
 a.edge(s,rev('01'.repeat(j)),tail);
 if(step)a.edge(tail,rev('01'.repeat(step)),tail);
 a.edge(tail,'101'+rev('0101'),data);if(loopA)a.edge(data,rev('010101'),data);
 a.edge(data,rev('011101'),k);if(loopK)a.edge(k,rev('011101'),k);
 a.edge(k,'101#0'+old,e);a.a[e]=true;
 return minimize(determinize(a,[s],cap));
}


function search(base,dom){
 let d=and(dom,base); const sequence=[d.t.length];
 for(let i=0;i<18;i++){
  check.equal(commonWord(d,protectedWords),null);
  const p=and(dom,exactPre(d,dom,cap).dfa);
  if(commonWord(p,complement(d))===null){console.error(JSON.stringify(sequence));return d;}
  const u=or(d,p);
  check.equal(commonWord(u,protectedWords),null);
  d=minus(widen(u,3,dom,cap),protectedWords);
  sequence.push(d.t.length);
 }
 throw Error('did not close');
}
let w=seed,protectedWords={t:[[0,0,0]],a:[false]};
for(let i=0;i<24;i++){
 protectedWords=or(protectedWords,singleton(w));w=directImage(w);if(!w)break;
}
const d1=search(or(family(0,3,'anc',true),family(4,6,'anc',true)),domain);
const dom2=minus(domain,padded(d1));
const d2=and(dom2,or(fast(0,3),fast(1,6)));
check.equal(commonWord(exactPre(d2,dom2,cap).dfa,dom2),null);
const dom3=minus(dom2,padded(d2));
const d3=search(or(directGen(0,3,true,true),directGen(1,6,true,true)),dom3);
const u=or(or(d1,d2),d3),bad=padded(u);
const safe=minus(minus(minus(g.allow,padded(prior)),padded(framed)),padded(j6)), inv=minus(safe,bad);
const pre=exactPre(u,safe,cap),post=image(inv,cap);
const read=(z,q,w)=>w.reduce((s,b)=>z.t[s][b],q);
const rows=[],idx=new Map();
function id(v){const k=v.join();if(!idx.has(k)){idx.set(k,rows.length);rows.push(v);}return idx.get(k)}
for(const [q,pre] of g.entries)id([q,0,read(bad,0,pre)]);
let finals=0,edges=0,prunes=0;
for(const [q,p,r] of rows){
 if(!inv.a[p]&&inv.t[p].every(v=>v===p)){prunes++;continue;}
 if(g.final[q]&&inv.a[p]){check(!bad.a[read(bad,r,g.final[q])]);finals++;}
 for(const [b,t,w] of g.edges[q]){id([t,inv.t[p][b],read(bad,r,w)]);edges++;}
}
const targets=[or(family(0,3,'anc',true),family(4,6,'anc',true)),or(fast(0,3),fast(1,6)),
 or(directGen(0,3,true,true),directGen(1,6,true,true))];
const stats={canonical:domain.t.length,oldSafe:safe.t.length,components:[d1,d2,d3].map(d=>d.t.length),union:u.t.length,padded:bad.t.length,newAllowed:inv.t.length,post:post.t.length,
 seedIncluded:accept(inv,seed),preVsComplement:commonWord(pre.dfa,complement(bad)),postVsBad:commonWord(post,bad),
 targetVsAllowed:targets.map(t=>commonWord(t,inv)),rows:rows.length,finals,prunes,edges};
check(stats.seedIncluded);check.equal(stats.preVsComplement,null);check.equal(stats.postVsBad,null);
check(stats.targetVsAllowed.every(x=>x===null));
if(process.argv[2]==="json"){console.log(JSON.stringify(u));process.exit(0);}
console.log(stats);
const A='01', P='101', K='011101',enc=(x,L,R)=>[...R].reverse().join('')+'#'+x+L;
const {tape,sides}=require('./f368-two-sweep.cjs'),{transition}=require('./f368-replay.cjs');let count=0,total=0;
for(const N of [1,2,3,7])for(let m=0;m<5;m++)for(let t=0;t<6;t++)for(const type of [0,1]){
 const j=type===0?3*t:6*t+1,R=P+K.repeat(N)+A.repeat(3*m+2)+P+A.repeat(j),w=enc('0','101',R);
 check(accept(targets[2],w));check(!accept(inv,w));let p=tape('0','101',R),n=30*N+30*m+(type===0?39+14*t:95+84*t);
 for(let i=0;i<n;i++)check(transition(p));
 check(p.q===3&&sides(p).x==='1'&&!transition(p));
 count++;total+=n;
}
const rem=decoder(commonWord(and(inv,family(7,0,'direct',false)),inv)),p=tape(rem.x,rem.L,rem.R);let moves=0;while(transition(p)){moves++;check(moves<1000)}
const remP=commonWord(exactPre(and(inv,family(7,0,'direct',false)),inv,cap).dfa,inv);
const tail={count,total,rem,moves,remP:remP&&decoder(remP)};console.log(tail);

