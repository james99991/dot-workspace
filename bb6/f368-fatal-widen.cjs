"use strict";
const A=require("node:assert/strict");
const {ALPH,accept,encode,decoder,commonWord,minimize,specialize}=require("./f368-outer-preimage.cjs");
const {nfa,determinize,product,complement,qualifiedTagged,widen,reverseDFA}=require("./f368-regular-quotient.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const {fatalPattern}=require("./f368-fatal-family-search.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const seed=encode("0","","101");
const union=(a,b)=>minimize(product(a,b,(x,y)=>x||y));
const intersect=(a,b)=>minimize(product(a,b,(x,y)=>x&&y));
function anchorPrefix(n,cap){
 const a=nfa(cap*4),s=a.id();
 let u={x:"0",L:"",R:"101"};
 const seen=new Set();
 for(let i=0;i<n;i++){
  const w=encode(u.x,u.L,u.R);
  A(!seen.has(w));seen.add(w);
  const p=a.id();a.a[p]=true;a.edge(s,w,p);
  u=episode(u.x,u.L,u.R);A(!u.hit);
 }
 return minimize(determinize(a,[s],cap));
}
function tryWiden(k,both,cap,depth,anchors,mode="fatal"){
 const dom=qualifiedTagged(cap),target=mode==="stop"?
   intersect(dom,minimize(specialize({t:[[0,0,0]],a:[false]},cap))):fatalPattern(cap,dom,true);
 const prefix=anchorPrefix(anchors,cap),guard=product(dom,prefix,(a,b)=>a);
 const right=both?reverseDFA(guard,cap):null;
 let d=target;
 const logs=[];
 for(let i=0;i<depth;i++){
  const bad=commonWord(d,prefix);
  if(bad!==null)return {k,both,anchors,i,logs,knownBlankPrefixAdmitted:decoder(bad)};
  let look;
  try{
   look=exactPre(d,dom,cap);
   const p=look.dfa;
   if(commonWord(p,complement(d))===null) {
    A(accept(d,seed)===false);A(commonWord(target,complement(d))===null);
    return {k,both,anchors,i,logs,closedBackwardSuperset:d.t.length,dfa:d};
   }
   const v=union(d,p);
   logs.push([d.t.length,p.t.length,v.t.length,look.nodes]);
   let next=widen(v,k,guard,cap);
   if(both)next=intersect(next,reverseDFA(widen(reverseDFA(v,cap),k,right,cap),cap));
   A.equal(commonWord(v,complement(next)),null);
   A.equal(commonWord(next,complement(dom)),null);
   d=next;
  }catch(e){if(!/ cap$/.test(e.message))throw e;return {k,both,anchors,i,logs,error:e.message};}
 }
 return {k,both,anchors,logs,unclosed:true};
}
if(require.main===module){
 const cap=Number(process.argv[2]??80000),depth=Number(process.argv[3]??14),anchors=Number(process.argv[4]??24);
 for(const w of (process.argv[5]??"1,2,3,4,6,8").split(","))
  for(const both of [false,true])console.log(JSON.stringify(tryWiden(Number(w),both,cap,depth,anchors,process.argv[6]??"fatal")));
}

module.exports={tryWiden,anchorPrefix};
