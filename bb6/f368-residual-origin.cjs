"use strict";
const A=require("node:assert/strict");
const {graph}=require("./f368-fatal-product-graph.cjs");
const {ALPH,advance,finish,init,minimize,commonWord}=require("./f368-outer-preimage.cjs");
const {image,product,complement,nfa,determinize}=require("./f368-regular-quotient.cjs");
const cap=35000, allowed=graph().allow;
const and=(a,b)=>minimize(product(a,b,(a,b)=>a&&b));
const or=(a,b)=>minimize(product(a,b,(a,b)=>a||b));
function stopDfa(which){
 const nf=nfa(cap),map=new Map(),table=[];
 function id(st,tag,old){
  const k=JSON.stringify([st,tag,old]);if(!map.has(k)){map.set(k,nf.id());table.push([st,tag,old]);}
  return map.get(k);
 }
 function step(st,tag,old,b){
  const q=st[0]==="L"?Math.min(2,old+1):old;
  return advance(st,b).map(([v])=>[v,st[3]!=="H"&&v[3]==="H"?q:tag,q]);
 }
 let roots=[[init,3,0]];
 for(let i=0;i<2;i++)roots=roots.flatMap(([st,e,k])=>step(st,e,k,"0"));
 const starts=roots.map(([st,e,k])=>id(st,e,k));
 for(const [i,[st,e,k]] of table.entries()){
  const x=finish(st);
  nf.a[i]=!!x&&x.hit&&e===which;
  for(let b=0;b<3;b++)nf.t[i][b]=step(st,e,k,ALPH[b]).map(([st,e,k])=>id(st,e,k));
 }
 return and(allowed,minimize(determinize(nf,starts,cap)));
}
function shortest(d){
 const q=[[0,""]],seen=new Set();
 for(const [s,w] of q){
  if(seen.has(s))continue;
  seen.add(s);
  if(d.a[s])return w;
  for(let b=0;b<3;b++)q.push([d.t[s][b],w+ALPH[b]]);
 }
 return null;
}
const parts=[0,1,2,3].map(stopDfa);
for(let i=0;i<parts.length;i++)for(let j=i+1;j<parts.length;j++)A.equal(commonWord(parts[i],parts[j]),null);
const full=and(allowed,minimize(require("./f368-outer-preimage.cjs").specialize({t:[[0,0,0]],a:[false]},cap)));
const sum=parts.reduce(or);
A.equal(commonWord(full,complement(sum)),null);A.equal(commonWord(sum,complement(full)),null);
const tags=["virtual-bank","first-old-left-bit","interior-old-left","footer-only"];
const report=parts.map((d,i)=>({tag:tags[i],states:d.t.length,post:[]}));
let d=allowed;
for(let i=0;i<=7;i++){
 for(const [k,p] of parts.entries())report[k].post.push(shortest(and(p,d)));
 if(i<7)d=image(d,cap);
}
for(const x of report)console.log(JSON.stringify(x));
