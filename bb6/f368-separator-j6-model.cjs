"use strict";
const A=require("node:assert/strict");
const {graph}=require("./f368-fatal-product-graph.cjs");
const {accept,decoder,commonWord,minimize}=require("./f368-outer-preimage.cjs");
const {nfa,determinize,product,complement,image}=require("./f368-regular-quotient.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");

const cap=35000,old=graph().allow,bad=require("./f368-separator-j6-candidate.json");
const prior=require("./f368-extended-fatal-guard.json");
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const d=and(old,complement(bad));
const P="101",K="011101",I="01", rev=s=>[...s].reverse().join("");
function target(j,step){
 const a=nfa(cap),s=a.id(),tail=a.id(),readA=a.id(),readK=a.id(),e=a.id();
 a.edge(s,rev(I.repeat(j)),tail);
 if(step)a.edge(tail,rev(I.repeat(step)),tail);
 a.edge(tail,P+rev(I.repeat(2)),readA);
 a.edge(readA,rev(I.repeat(3)),readA);
 a.edge(readA,rev(K),readK);
 a.edge(readK,rev(K),readK);
 a.edge(readK,P+"#01",e);a.a[e]=true;
 for(const bit of "01")a.edge(e,bit,e);
 return minimize(determinize(a,[s],cap));
}
A(accept(d,"101#0"));
A.equal(commonWord(and(old,prior),complement(bad)),null);
const pre=exactPre(bad,old,cap),post=image(d,cap);
A.equal(commonWord(pre.dfa,complement(bad)),null);
A.equal(commonWord(post,bad),null);
A.equal(commonWord(d,target(6,0)),null);
const witnesses=[[0,3],[1,6]].map(([j,step])=>{
 const r=commonWord(d,target(j,step));
 A.notEqual(r,null);
 return {j,step,tape:decoder(r)};
});
console.log(JSON.stringify({forbiddenStates:bad.t.length,allowedStates:d.t.length,
  imageStates:post.t.length,preimageStates:pre.dfa.t.length,allJ6ExcludedInModel:true,
  witnesses,leanLiteralBridgeForThisDFA:false,blankTapeVerdict:false}));
