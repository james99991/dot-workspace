"use strict";
const check=require("node:assert/strict");
const {graph}=require('./f368-fatal-product-graph.cjs');
const {nfa,determinize,product,complement,image}=require('./f368-regular-quotient.cjs');
const {minimize,commonWord,accept,decoder}=require('./f368-outer-preimage.cjs');
const {exactPre}=require('./f368-success-preimage.cjs');
const cap=35000,g=graph();
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const prior=require('./f368-extended-fatal-guard.json');
const domain=and(g.allow,complement(prior));
const seed='101#0';

function family(){
 const a=nfa(cap),s=a.id(),tail=a.id(),data=a.id(),more=a.id(),e=a.id(),rev=w=>[...w].reverse().join("");
 a.edge(s,"",tail);a.edge(tail,rev("01".repeat(3)),tail);
 const tail2=a.id();a.edge(s,rev("01"),tail2);a.edge(tail2,rev("01".repeat(6)),tail2);
 for(const q of [tail,tail2])a.edge(q,"101"+rev("0101"),data);
 a.edge(data,rev("010101"),data);
 a.edge(data,rev("10101101011")+"#0",e);
 a.edge(data,rev("011101"),more);
 a.edge(more,rev("011101"),more);
 a.edge(data,rev("10101011011")+"#0",e);
 a.edge(more,rev("10101011011")+"#0",e);a.a[e]=true;
 return minimize(determinize(a,[s],cap));
}
function padded(d){
 const a=nfa(cap),s=a.id();d.t.forEach(()=>a.id());a.edge(s,"0",s);a.edge(s,"",1);
 const e=a.id();a.a[e]=true;a.edge(e,"0",e);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>a.edge(p+1,"01#"[b],q+1));if(d.a[p])a.edge(p+1,"",e);});
 return minimize(determinize(a,[s],cap));
}
const base=family();
const d=require("./f368-framed-connector-guard.json");
const bad=padded(d), safe=and(g.allow,complement(padded(prior))), inv=and(safe,complement(bad));
const pre=exactPre(d,safe,cap);
const independentPost=image(inv,cap);
const read=(z,q,w)=>w.reduce((s,b)=>z.t[s][b],q);
const rows=[],idx=new Map();
function id(v){const k=v.join();if(!idx.has(k)){idx.set(k,rows.length);rows.push(v);}return idx.get(k)}
for(const [q,pre] of g.entries)id([q,0,read(bad,0,pre)]);
let finals=0,edges=0,prunes=0;
for(const [q,p,r] of rows){
 if(p===1&&!inv.a[p]&&inv.t[p].every(v=>v===p)){prunes++;continue;}
 if(g.final[q]&&inv.a[p]){check(!bad.a[read(bad,r,g.final[q])]);finals++;}
 for(const [b,t,w] of g.edges[q]){id([t,inv.t[p][b],read(bad,r,w)]);edges++;}
}
const stats={bad:d.t.length,badPadded:bad.t.length,inv:inv.t.length,post:independentPost.t.length,priorSafe:safe.t.length,
 seedIncluded:accept(inv,seed),safeMatchesCanonical:commonWord(safe,complement(domain))===null && commonWord(domain,complement(safe))===null,
 preVsBad:commonWord(pre.dfa,complement(bad)),postVsBad:commonWord(independentPost,d),postVsPaddedBad:commonWord(independentPost,bad),
 targetVsInv:commonWord(base,inv),targetVsUnpaddedBad:commonWord(and(base,safe),complement(d)),
 rows:rows.length,finals,edges,prunes,priorSafeBypass:commonWord(pre.dfa,complement(d))};

check.equal(stats.preVsBad,null);
check.equal(stats.postVsPaddedBad,null);
check.equal(stats.targetVsInv,null);
check(stats.seedIncluded&&stats.safeMatchesCanonical);

function directFamily(j,step){
 const a=nfa(cap),s=a.id(),tail=a.id(),data=a.id(),k=a.id(),e=a.id(),rev=w=>[...w].reverse().join("");
 a.edge(s,rev("01".repeat(j)),tail);
 if(step)a.edge(tail,rev("01".repeat(step)),tail);
 a.edge(tail,"101"+rev("0101"),data);
 a.edge(data,rev("010101"),data);
 a.edge(data,rev("011101"),k);
 a.edge(k,rev("011101"),k);
 a.edge(k,"101#01",e);a.a[e]=true;
 for(const b of "01")a.edge(e,b,e);
 return minimize(determinize(a,[s],cap));
}

const d407=inv;
function leftProjection(f){
 const t=f.t,a=f.a, r=[0];for(const q of r)for(const b of [0,1])if(!r.includes(t[q][b]))r.push(t[q][b]);
 const starts=[...new Set(r.map(q=>t[t[q][2]][0]))];
 const n=nfa(cap),s=n.id();t.forEach(()=>n.id());
 for(const q of starts)n.edge(s,"",q+1);
 t.forEach((v,p)=>{for(const b of [0,1])n.edge(p+1,String(b),v[b]+1);n.a[p+1]=a[p]});
 return minimize(determinize(n,[s],cap));
}
const left01={t:[[1,0,2],[1,3,2],[2,2,2],[3,3,2]],a:[false,false,false,true]};
const projection=[];
for(const [j,step] of [[0,3],[1,6],[6,0],[7,0]]){
 const f=and(directFamily(j,step),d407),z=leftProjection(f);
 check.equal(commonWord(z,complement(left01)),null);
 check(accept(z,"101"));check(!accept(z,"1"));
 projection.push({j,step,states:z.t.length});
}

const {encode}=require("./f368-outer-preimage.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const P="101",K="011101",I="01";
let examined=0,rawMoves=0,previouslyAllowed=0;
function replay(L,R,time){
 const c=tape("0",L,R);
 for(let i=0;i<time;i++)check(transition(c));
 check.equal(c.q,3);check.equal(sides(c).x,"1");check(!transition(c));rawMoves+=time;
}
for(let n=1;n<=6;n++)for(let m=0;m<5;m++)for(let t=0;t<4;t++)for(const type of ["triple","double"]){
 const j=type==="triple"?3*t:6*t+1;
 const right=(n===1?"10101101011":"10101011011"+K.repeat(n-2))+I.repeat(3*m+2)+P+I.repeat(j);
 const w=encode("0","",right),time=(n===1?46:86)+30*n+30*m+(type==="triple"?39+14*t:95+84*t);
 check(accept(base,w));check(!accept(inv,w));if(accept(safe,w))previouslyAllowed++;
 replay("",right,time);examined++;
}
const remaining=[];
for(const [j,time] of [[6,97],[7,209]]){
 const right=P+K+I.repeat(2)+P+I.repeat(j);
 check(!accept(inv,encode("0","1",right)));check(accept(inv,encode("0","101",right)));
 replay("101",right,time);
 remaining.push({j,left:"101",time});
}
console.log(JSON.stringify({stats,projection,preparedAncestors:examined,previouslyAllowed,
 rawMoves,remaining,blankTapeVerdict:false}));
