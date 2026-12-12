"use strict";
const A=require("node:assert/strict");
const {graph}=require("./f368-fatal-product-graph.cjs");
const {image,nfa,determinize,product,complement,singleton}=require("./f368-regular-quotient.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const {minimize,specialize,commonWord,encode,decoder,accept}=require("./f368-outer-preimage.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const {auditOne}=require("./f368-first-exit-audit.cjs");
const cap=35000, allowed=graph().allow;
const and=(a,b)=>minimize(product(a,b,(a,b)=>a&&b));
const adj={t:[[0,0,1],[2,2,5],[2,3,5],[2,4,5],[4,4,5],[5,5,5]],a:[false,false,false,false,true,false]};
const halt=minimize(specialize({t:[[0,0,0]],a:[false]},cap));
const pure=and(and(allowed,complement(adj)),complement(halt));
const born=exactPre(and(allowed,adj),pure,cap).dfa;

// R=P tokens; P=101, K=011101, A=01. We work in reverse
// reading order. An A-run can have residue 0 mod three.
// The exception budget allows at most k residue-1 runs.
function grammar(k){
 const n=nfa(cap),s=n.id(),state=[],end=n.id();
 n.a[end]=true;for(const b of ["0","1"])n.edge(end,b,end);
 for(let u=0;u<=k;u++)for(let r=0;r<3;r++)state.push(n.id());
 const id=(u,r)=>state[u*3+r];
 n.edge(s,"",id(0,0));
 for(let u=0;u<=k;u++)for(let r=0;r<3;r++){
   const q=id(u,r);
   n.edge(q,"10",id(u,(r+1)%3));
   if(r===0||u<k&&r===1){
    const v=id(u+r,0);
    n.edge(q,"101110",v);n.edge(q,"101",v);n.edge(q,"101#01",end);
   }
 }
 return minimize(determinize(n,[s],cap));
}
const n=nfa(cap),s=n.id(),e=n.id();for(const b of ["0","1"])n.edge(s,b,s);n.edge(s,"#01",e);n.a[e]=true;
for(const b of ["0","1"])n.edge(e,b,e);
const left1=minimize(determinize(n,[s],cap));
const words=[];
let u={x:"0",L:"",R:"101"};
for(let i=0;i<320;i++){words.push(encode(u.x,u.L,u.R));u=episode(u.x,u.L,u.R);}
for(let exceptions=0;exceptions<=2;exceptions++){
 const gate=grammar(exceptions);
 const D=and(pure,minimize(product(left1,gate,(a,b)=>!a||b)));
 const bad=commonWord(D,born),over=image(D,cap),out=commonWord(over,complement(D));
 const fail=words.findIndex(w=>!accept(D,w));
 const pre=out&&commonWord(exactPre(singleton(out),D,cap).dfa,D);
 if(pre!==null){
   const q=decoder(pre),t=auditOne(q,true).p;
   A(!t.hit);A.equal(encode(t.x,t.L,t.R),out);
 }
 if(exceptions===1){A.equal(bad,null);A.equal(fail,-1);A(out!==null);}
 console.log(JSON.stringify({exceptions,grammarStates:gate.t.length,candidateStates:D.t.length,
  birthInCandidate:bad,firstModelPrefixMiss:fail,closureFailure:out,preparedParent:pre}));
}
