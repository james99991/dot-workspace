"use strict";
const A=require("node:assert/strict");
const {graph}=require("./f368-fatal-product-graph.cjs");
const {minimize,accept,encode,decoder,commonWord}=require("./f368-outer-preimage.cjs");
const {nfa,determinize,product,complement,image}=require("./f368-regular-quotient.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const {auditOne}=require("./f368-first-exit-audit.cjs");
const old=require("./f368-extended-fatal-guard.json"),cap=35000;
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const d=and(graph().allow,complement(old));
const adj={t:[[0,0,1],[2,2,5],[2,3,5],[2,4,5],[4,4,5],[5,5,5]],a:[false,false,false,false,true,false]};
const clean=and(d,complement(adj));
function emptyPrefix(p){
 const a=nfa(cap),s=a.id(),e=a.id();
 for(const b of "01")a.edge(s,b,s);
 a.edge(s,[...p].reverse().join("")+"#0",e);a.a[e]=true;
 return minimize(determinize(a,[s],cap));
}
const empty=emptyPrefix("");
const aligned={
 t:[[0,0,1],[2,5,5],[2,3,5],[4,5,5],[3,3,5],[5,5,5]],
 a:[false,false,true,true,true,false]
}; // A0, leading zeros, then all subsequent 1s on the same parity
const out=image(d,cap);
const rows=[];
for(const [branch,s] of ["1010110101101","1010101101101"].entries()){
 const y=emptyPrefix(s),p=exactPre(y,d,cap).dfa;
 A.equal(commonWord(and(p,d),empty),null);
 A.equal(commonWord(and(p,d),aligned),null);
 const w=commonWord(p,clean);
 if(branch===0)A.equal(w,null);
 else A(w!==null);
 const prec=commonWord(p,p),c=decoder(prec),v=auditOne(c,true).p;
 A(!v.hit);A(accept(y,encode(v.x,v.L,v.R)));A(accept(out,encode(v.x,v.L,v.R)));
 if(w!==null){
  const cc=decoder(w),vv=auditOne(cc,true).p;
  A(!cc.L.includes("11"));A(!vv.hit);
  A(accept(y,encode(vv.x,vv.L,vv.R)));
 }
 rows.push({stem:s,preimageStates:p.t.length,hasCleanParent:w!==null,
  hasEmptyA0Parent:false,hasAlignedA0Parent:false});
}
console.log(JSON.stringify({rows,blankTapeVerdict:false}));
