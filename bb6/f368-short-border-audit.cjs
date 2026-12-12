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
for(const f of ['extended-fatal-guard','framed-connector-guard','separator-j6-candidate','left101-canonical',
  'middle-fatal-guard','seam-fatal-guard'])
 dom=minus(dom,padded(require('./f368-'+f+'.json')));
const noHit=minimize(specialize({t:[[0,0,0]],a:[false]},cap,dom));
const hit=minus(dom,noHit), h=commonWord(hit,dom);
console.error({dom:dom.t.length,hit:hit.t.length,shortest:h&&decoder(h)});
const {tape,sides}=require('./f368-two-sweep.cjs');
const {transition}=require('./f368-replay.cjs');
if(h) {
 const z=decoder(h),raw=tape(z.x,z.L,z.R); let n=0;
 while(transition(raw)) {n++; if(n>200000)throw Error('clock limit');}
 console.error({n,halt:raw.q===3&&sides(raw).x==='1'});
}
A(!accept(hit,'101#0'));

function boundedTail(l,r) {
 const d=nfa(cap),s=d.id(),after=d.id();
 if(r===null){d.edge(s,'0',s);d.edge(s,'1',s);d.edge(s,'#',after);}
 else {
  let q=s;
  for(let i=0;i<=r;i++){
   d.edge(q,'#',after);
   if(i<r){const p=d.id();d.edge(q,'0',p);d.edge(q,'1',p);q=p;}
  }
 }
 const h=d.id();
 d.edge(after,'0',h);d.edge(after,'1',h);
 if(l===null){d.edge(h,'0',h);d.edge(h,'1',h);d.a[h]=true;}
 else {
  let q=h;
  for(let i=0;i<=l;i++){
   d.a[q]=true;
   if(i<l){const p=d.id();d.edge(q,'0',p);d.edge(q,'1',p);q=p;}
  }
 }
 return minimize(determinize(d,[s],cap));
}

const wanted=or(and(hit,boundedTail(null,8)),and(hit,boundedTail(4,12)));
const p=and(dom,exactPre(wanted,dom,cap).dfa);
A.equal(commonWord(p,dom),null);
const pad=padded(wanted), refined=minus(dom,pad);
A(accept(refined,'101#0'));
A.equal(commonWord(image(refined,cap),pad),null);
const shortest=commonWord(and(hit,refined),refined);
const z=decoder(shortest),raw=tape(z.x,z.L,z.R);let n=0;while(transition(raw)){n++;A(n<1000);}
A(raw.q===3&&sides(raw).x==='1');
console.error({wanted:wanted.t.length,padded:pad.t.length,refined:refined.t.length,shortest:z,n});
console.log(JSON.stringify(wanted));
