"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {exactPre}=require("./f368-success-preimage.cjs");
const {image,product,complement,nfa,determinize,singleton}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord,accept,decoder,specialize}=require("./f368-outer-preimage.cjs");
const cap=60000;
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const minus=(a,b)=>and(a,complement(b));
function padded(d){
 const a=nfa(cap),s=a.id();d.t.forEach(()=>a.id());a.edge(s,"0",s);a.edge(s,"",1);
 const e=a.id();a.a[e]=true;a.edge(e,"0",e);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>a.edge(p+1,"01#"[b],q+1));if(d.a[p])a.edge(p+1,"",e);});
 return minimize(determinize(a,[s],cap));
}
let dom=g.allow;
for(const f of ['extended-fatal-guard','framed-connector-guard','separator-j6-candidate'])
 dom=minus(dom,padded(require('./f368-'+f+'.json')));



if(process.argv[2]==="all" || process.argv[2]==="full33")
 for(const f of ['left101-canonical','middle-fatal-guard','seam-fatal-guard'])
 dom=minus(dom,padded(require('./f368-'+f+'.json')));
const noHit=minimize(specialize({t:[[0,0,0]],a:[false]},cap,dom));
const hit=minus(dom,noHit),seed='101#0';

function rect(x,L,R,rightFree=true){
 const a=nfa(cap),s=a.id(),e=a.id();
 for(const b of '01'){if(rightFree)a.edge(s,b,s);a.edge(e,b,e);}
 a.edge(s,[...R].reverse().join('')+'#'+x+L,e);a.a[e]=true;
 return minimize(determinize(a,[s],cap));
}
function box(r,l){
 const a=nfa(cap),s=a.id(),h=a.id();let q=s;
 for(let i=0;;i++){
  a.edge(q,'#',h);
  if(r===null){for(const b of '01')a.edge(q,b,q);break;}
  if(i===r)break;
  const p=a.id();for(const b of '01')a.edge(q,b,p);q=p;
 }
 q=a.id();for(const b of '01')a.edge(h,b,q);
 for(let i=0;;i++){
  a.a[q]=true;
  if(l===null){for(const b of '01')a.edge(q,b,q);break;}
  if(i===l)break;
  const p=a.id();for(const b of '01')a.edge(q,b,p);q=p;
 }
 return minimize(determinize(a,[s],cap));
}
const frame19=rect('0','011','10101101'),frame63=rect('1','00011','10101110100'),frame33=rect('0','00011','10101010110');
// Canonical encodings may omit the zero cells at the end of a read frame.
const literal33=or(frame33,rect('0','00011','1010101011',false));
const literal63=or(frame63,rect('1','00011','101011101',false));
const border=[box(14,null),box(16,18),box(19,10),box(null,4)].reduce(or);
const reg=[and(frame19,border),and(literal33,border),literal63].reduce(or);


const opt=process.argv[2]||"literal";
const target=opt==="all"?and(hit,border):opt==="full33"?literal33:reg;
let cur=and(dom,target),all=cur;
const seq=[cur.t.length];
let closed=false;
for(let i=0;i<6;i++){
 const p=and(dom,exactPre(cur,dom,cap).dfa), next=minus(p,all);
 if(commonWord(next,dom)===null){closed=true;break;}
 A(!accept(next,seed));
 cur=next;all=or(all,next);seq.push(cur.t.length);
}
A(closed);
const pad=padded(all),safe=minus(dom,pad);
A(accept(safe,seed));
A.equal(commonWord(target,safe),null);
A.equal(commonWord(image(safe,cap),pad),null);
A.equal(commonWord(exactPre(all,dom,cap).dfa,complement(pad)),null);
const read=(z,q,w)=>w.reduce((s,b)=>z.t[s][b],q);
const rows=[],idx=new Map();
function id(v){const k=v.join();if(!idx.has(k)){idx.set(k,rows.length);rows.push(v);}return idx.get(k)}
for(const [q,pre] of g.entries) id([q,0,read(pad,0,pre)]);
let finals=0,edges=0,prunes=0;
for(const [q,p,r] of rows){
 if(!safe.a[p]&&safe.t[p].every(v=>v===p)){prunes++;continue;}
 if(g.final[q]&&safe.a[p]){A(!pad.a[read(pad,r,g.final[q])]);finals++;}
 for(const [b,t,w] of g.edges[q]){id([t,safe.t[p][b],read(pad,r,w)]);edges++;}
}
const {transition}=require('./f368-replay.cjs'),{tape,sides}=require('./f368-two-sweep.cjs');
const q=tape('0','00011','10101010110'),access=[];
while(true){access.push(q.head);if(!transition(q))break;}
A.equal(q.ticks,33);A.equal(q.q,3);A.equal(sides(q).x,'1');
A.equal(Math.min(...access),-5);A.equal(Math.max(...access),11);
console.error(JSON.stringify({opt,seq,guard:all.t.length,padded:pad.t.length,allowed:safe.t.length,rows:rows.length,finals,edges,prunes}));
if(process.argv[3]==='json')console.log(JSON.stringify(all));

