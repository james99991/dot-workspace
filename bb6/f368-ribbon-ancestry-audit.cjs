"use strict";
const A=require("node:assert/strict");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const {encode,accept,minimize,commonWord}=require("./f368-outer-preimage.cjs");
const {image,nfa,determinize,product,complement}=require("./f368-regular-quotient.cjs");
const {graph}=require("./f368-fatal-product-graph.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const allowed=graph().allow, cap=30000, post=image(allowed,cap);
let parentCases=0, stopCases=0, transitions=0;
function advance(c,ticks){
 for(let i=0;i<ticks;i++){A(transition(c));transitions++;}
}
for(let n=1;n<=12;n++)for(let m=2;m<=18;m++){
 const R="10101"+"011".repeat(n)+"01".repeat(m); 
 const possible=m>=5||(m===4&&n===1);
 for(const tail of ["","101","110101","0001"]){
  const u={x:"0",L:"1"+tail,R};
  const v=encode(u.x,u.L,u.R);
  A(accept(allowed,v));A.equal(accept(post,v),possible);
  const c=tape(u.x,u.L,u.R);
  advance(c,21);A.equal(c.q,3);A.equal(sides(c).x,"1");A.equal(sides(c).L,tail);A(!transition(c));stopCases++;
  if(!possible)continue;
  const j=m-4, Lp="100".repeat(n)+"0011"+tail,Rp="10101"+"01".repeat(j)+"1101";
  A(accept(allowed,encode("0",Lp,Rp)));
  const p=tape("0",Lp,Rp);
  advance(p,14*j+75+3*n);A.equal(p.q,0);A.deepEqual(sides(p),u);parentCases++;
 }
}
const nf=nfa(cap),s=nf.id(),b=nf.id(),q=nf.id(),end=nf.id();
nf.edge(s,"1010",b);nf.edge(b,"10",b);nf.edge(b,"110",q);nf.edge(q,"110",q);nf.edge(q,"10101#01",end);
nf.a[end]=true;for(const ch of ["0","1"])nf.edge(end,ch,end);
const target=minimize(product(allowed,determinize(nf,[s],cap),(x,y)=>x&&y));
const pr=exactPre(target,allowed,cap).dfa;
const adj={t:[[0,0,1],[2,2,5],[2,3,5],[2,4,5],[4,4,5],[5,5,5]],a:[false,false,false,false,true,false]};
A.equal(commonWord(pr,complement(adj)),null);
console.log(JSON.stringify({parentCases,stopCases,transitions,canonicalRibbon:target.t.length,exactPreimage:pr.t.length,
  allModeledParentsHaveOld11:true,blankVerdict:false}));
