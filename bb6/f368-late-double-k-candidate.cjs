"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {nfa,determinize,product,complement,image}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord,accept,decoder,specialize}=require("./f368-outer-preimage.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const {transition}=require("./f368-replay.cjs"),{tape,sides}=require("./f368-two-sweep.cjs");
const raw=require("./f368-stop-graph.json"),cap=60000;
const alph="01#", n=nfa(cap);
raw.t.forEach(()=>n.id());
raw.t.forEach((v,p)=>v.forEach((qs,b)=>qs.forEach(q=>n.edge(p,alph[b],q))));
raw.a.forEach((yes,p)=>n.a[p]=yes);
const stop=minimize(determinize(n,raw.roots,cap));
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const minus=(a,b)=>and(a,complement(b));
const old=minimize(specialize({t:[[0,0,0]],a:[false]},cap));
const mismatch=minimize(product(old,stop,(a,b)=>a!==b));
A.equal(commonWord(g.allow,mismatch),null);
const seed="101#0"; A(!accept(stop,seed));
if(process.argv[2]==="classifier"){
 console.log(JSON.stringify({graph:raw.t.length,dfa:stop.t.length,independentClassifierAgreement:true}));
 process.exit(0);
}
function padded(d){
 const a=nfa(cap),s=a.id();d.t.forEach(()=>a.id());a.edge(s,"0",s);a.edge(s,"",1);
 const e=a.id();a.a[e]=true;a.edge(e,"0",e);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>a.edge(p+1,alph[b],q+1));if(d.a[p])a.edge(p+1,"",e);});
 return minimize(determinize(a,[s],cap));
}
let dom=g.allow;
const refinements=["extended-fatal-guard","framed-connector-guard","separator-j6-candidate",
 "short-halt-literal-guard","long19-fixed-right-guard"];
for(const f of (process.argv[2]==="framed"?refinements.slice(0,2):refinements))dom=minus(dom,padded(require("./f368-"+f+".json")));
function box(r,l){
 const a=nfa(cap),s=a.id(),h=a.id();let q=s;
 for(let i=0;;i++){
  a.edge(q,'#',h);
  if(r===-1){for(const b of '01')a.edge(q,b,q);break;}
  if(i===r)break;
  const p=a.id();for(const b of '01')a.edge(q,b,p);q=p;
 }
 q=a.id();for(const b of '01')a.edge(h,b,q);
 for(let i=0;;i++){
  a.a[q]=true;
  if(l===-1){for(const b of '01')a.edge(q,b,q);break;}
  if(i===l)break;
  const p=a.id();for(const b of '01')a.edge(q,b,p);q=p;
 }
 return minimize(determinize(a,[s],cap));
}

if(process.argv[2]!=="framed") dom=minus(dom,padded(require('./f368-all-stop-right16-guard.json')));
const hit=and(dom,stop);
function side(x,L=null,prefix=false){
 const a=nfa(cap),s=a.id(),i=a.id(),e=a.id();
 for(const b of '01')a.edge(s,b,s);
 a.edge(s,'#'+x+(L??''),e);a.a[e]=true;
 if(L===null||prefix)for(const b of '01')a.edge(e,b,e);
 return minimize(determinize(a,[s],cap));
}

function pattern(seq){
 const a=nfa(cap),s=a.id(),e=a.id();let q=s;
 for(const [w,loop] of [...seq].reverse()){
  const p=a.id(),v=[...w].reverse().join('');
  if(loop){a.edge(q,v,q);a.edge(q,'',p);}else a.edge(q,v,p);
  q=p;
 }
 a.edge(q,'#0',e);a.a[e]=true;for(const z of '01')a.edge(e,z,e);
 return minimize(determinize(a,[s],cap));
}
const useRight=process.argv[2]==='right';
if(useRight)dom=minus(dom,padded(require('./f368-right-marginal-guard.json')));
const P=['101',false],A1=['01',true],K1=['011101',false];

const holes=or(side('0','01101'),side('0','011001')), k2=pattern([P,A1,K1,K1]);
const fatal=and(holes,pattern([P,['01',false],['010101',true],K1,K1]));
const base=dom;
let gate=and(base,fatal),c=gate,closed=false;
const sizes=[gate.t.length];
for(let i=0;i<8;i++){const p=and(base,exactPre(gate,base,cap).dfa), next=minus(p,c);if(commonWord(next,base)===null){closed=true;break;}A(!accept(next,seed));gate=next;c=or(c,next);sizes.push(gate.t.length);}
A(closed);
A.equal(commonWord(and(and(base,holes),k2),and(base,minus(fatal,stop))),null);
A.equal(commonWord(and(and(base,holes),and(k2,stop)),complement(fatal)),null);
const keep=minus(base,padded(c)), pr=exactPre(c,base,cap).dfa,f=image(keep,cap);
A(accept(keep,seed));A.equal(commonWord(keep,fatal),null);
A.equal(commonWord(pr,complement(padded(c))),null);A.equal(commonWord(f,padded(c)),null);
const bp=padded(c), read=(z,q,w)=>w.reduce((s,b)=>z.t[s][b],q);const rows=[],idx=new Map();
function id(v){const k=v.join();if(!idx.has(k)){idx.set(k,rows.length);rows.push(v)}}
for(const [q,pre] of g.entries)id([q,0,read(bp,0,pre)]);
let finals=0,edges=0,skip=0;
for(const [q,p,r] of rows){
 if(!keep.a[p]&&keep.t[p].every(v=>v===p)){skip++;continue;}
 if(g.final[q]&&keep.a[p]){A(!bp.a[read(bp,r,g.final[q])]);finals++;}
 for(const [b,t,w] of g.edges[q]){id([t,keep.t[p][b],read(bp,r,w)]);edges++;}
}
console.error(JSON.stringify({sizes,base:base.t.length,bad:c.t.length,padded:bp.t.length,keep:keep.t.length,rows:rows.length,finals,edges,skip}));
if(process.argv[3]==='json')console.log(JSON.stringify(c));

const symL=['','0','1','01','001','101010','110000111','100100110101'];
const X='101',Y='01',Z='011101';
let cases=0,moves=0;
for(let m=0;m<40;m++)for(const L of symL){
 const p=tape('0','011'+L,X+Y.repeat(1+3*m)+Z.repeat(2));
 const len=77+14*m;
 for(let i=0;i<len;i++)A(transition(p));
 A.equal(p.q,3);A.equal(sides(p).x,'1');A.equal(sides(p).L,L.replace(/0+$/,''));
 A.equal(sides(p).R,X+Z.repeat(m+2)+Y.repeat(3));A(!transition(p));
 cases++;moves+=len;
}
console.error(JSON.stringify({cases,moves}));

