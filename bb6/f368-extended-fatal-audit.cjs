"use strict";
const A=require("node:assert/strict");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const {graph}=require("./f368-fatal-product-graph.cjs");
const {accept,encode,commonWord,minimize}=require("./f368-outer-preimage.cjs");
const {product,image,complement,nfa,determinize}=require("./f368-regular-quotient.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const bad=require("./f368-extended-fatal-guard.json"), old=graph().allow,cap=35000;
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const P="101",Q="011",K=Q+P,I="01";
const rev=s=>[...s].reverse().join("");
const target=(()=>{
 const N=nfa(cap),s=N.id(),a=N.id(),k=N.id(),e=N.id();
 N.t[s]=[[],[],[],[]];
 for(const j of [1,3])N.edge(s,rev(I.repeat(j))+P+rev(I.repeat(2)),a);
 N.edge(a,rev(I.repeat(3)),a);
 N.edge(a,rev(K),k);N.edge(k,rev(K),k);
 N.edge(k,P+"#01",e);N.a[e]=true;
 for(const b of "01")N.edge(e,b,e);
 return minimize(determinize(N,[s],cap));
})();
A.equal(commonWord(and(old,target),complement(bad)),null);
const pred=exactPre(bad,old,cap),allowed=and(old,complement(bad));
A.equal(commonWord(pred.dfa,complement(bad)),null);
A.equal(commonWord(image(allowed,cap),bad),null);
A(accept(allowed,encode("0","","101")));
let protectedOld=0,excludedChecks=0,triples=0,doubleBirths=0,rawMoves=0;
const tails=["","01","10001","0100010101","101101","111001"];
for(let n=1;n<=5;n++)for(let m=0;m<7;m++)for(let j=0;j<6;j++)for(const L of tails){
 for(const type of ["triple","double"]){
  const suffixCount=type==="triple"?3*j:6*j+1;
  const src=P+K.repeat(n)+I.repeat(3*m+2)+P+I.repeat(suffixCount);
  const c=tape("0","1"+L,src);
  const time=30*n+30*m+(type==="triple"?39+14*j:95+84*j);
  for(let i=0;i<time;i++)A(transition(c));
  const resultR=type==="triple"?P+Q+K.repeat(m+j+n+1):
    P+Q+K.repeat(n+m)+P+I.repeat(3)+(K+I.repeat(3)).repeat(j);
  A.equal(c.q,3);A.deepEqual(sides(c),{x:"1",L,R:resultR});A(!transition(c));rawMoves+=time;
  if(type==="triple")triples++;else doubleBirths++;
  if(suffixCount===1||suffixCount===3){
   excludedChecks++;
   const w=encode("0","1"+L,src);
   A(accept(target,w));A(!accept(allowed,w));
   if(accept(old,w))protectedOld++;
  }
 }
}
const unresolved=[6,7].map(j=>[j,accept(allowed,encode("0","1",P+K+I.repeat(2)+P+I.repeat(j)))]);
A(unresolved.some(x=>x[1]));
console.log(JSON.stringify({bannedStates:bad.t.length,sourceStates:old.t.length,targetStates:target.t.length,
 predecessorStates:pred.dfa.t.length,checkedPreparedTriples:triples,checkedPreparedDoubleBirths:doubleBirths,
 checkedRawMoves:rawMoves,excludedChecks,formerlyAllowedTargets:protectedOld,widerResiduesStillAllowed:unresolved,blankTapeVerdict:false}));
