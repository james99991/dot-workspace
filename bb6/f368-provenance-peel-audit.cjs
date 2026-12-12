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

const {encode}=require('./f368-outer-preimage.cjs');
const empty={t:[[0,0,0]],a:[false]};
let live=refined, reject=empty;
const clocks=[];
const reverse=w=>[...w].reverse().join("");
function rectangle(z,l,r,leftFree,rightFree){
 const a=nfa(cap),s=a.id(),tail=a.id(),e=a.id();
 if(rightFree){a.edge(s,'0',s);a.edge(s,'1',s);}
 a.edge(s,reverse(z.R.slice(0,r))+'#'+z.x+z.L.slice(0,l),tail);
 a.edge(tail,'',e);if(leftFree){a.edge(tail,'0',tail);a.edge(tail,'1',tail);}
 a.a[e]=true;
 return minimize(determinize(a,[s],cap));
}
function finiteFence(d,D,depth) {
 let f=d,all=d;
 for(let i=0;i<depth;i++){
  const p=and(D,exactPre(f,D,cap).dfa);
  const added=minus(p,all);
  if(!commonWord(added,D))return {d:all,depth:i+1};
  if(accept(added,'101#0'))return null;
  all=or(all,added);f=added;
 }
 return null;
}
for(let i=0;i<24;i++){
 const h=and(hit,live),w=commonWord(h,live);
 if(!w){console.error('model no hits',i);break;}
 const z=decoder(w),raw=tape(z.x,z.L,z.R);let n=0;
 while(transition(raw)){n++;A(n<1000);}A(raw.q===3&&sides(raw).x==='1');
 let chosen=null;
 for(const [l,r] of [[z.L.length,z.R.length],[Math.max(0,z.L.length-1),z.R.length],[z.L.length,Math.max(0,z.R.length-1)],[Math.max(0,z.L.length-2),z.R.length]]) {
  try {
   const d=and(h,rectangle(z,l,r,true,true));
   const t=finiteFence(d,live,2);
   if(t && accept(d,w))chosen={...t,size:d.t.length,l,r,mode:'rect'};
  }catch(e){if(!/cap/.test(e.message))throw e;}
 }
 if(!chosen){
  try {
   const d=singleton(w),t=finiteFence(d,live,7);
   if(t)chosen={...t,size:d.t.length,l:z.L.length,r:z.R.length,mode:'exact'};
  }catch(e){if(!/cap/.test(e.message))throw e;}
 }
 if(!chosen){console.error('blocked',i,{z,n,live:live.t.length});break;}
 const pad=padded(chosen.d);live=minus(live,pad);reject=or(reject,chosen.d);
 A(accept(live,'101#0'));A(!accept(live,w));
 clocks.push({z,n,size:chosen.size,l:chosen.l,r:chosen.r,depth:chosen.depth,mode:chosen.mode,live:live.t.length});
 console.error(JSON.stringify(clocks.at(-1)));
}
const p2=and(refined,exactPre(reject,refined,cap).dfa);
A.equal(commonWord(p2,complement(padded(reject))),null);
A.equal(commonWord(image(live,cap),padded(reject)),null);
console.error({additional:reject.t.length,final:live.t.length,removed:clocks.length});
console.log(JSON.stringify(reject));
