"use strict";
const A=require("node:assert/strict");
const {graph}=require("./f368-fatal-product-graph.cjs");
const {accept,encode,decoder,ALPH,specialize,minimize,commonWord}=require("./f368-outer-preimage.cjs");
const {product,image,complement}=require("./f368-regular-quotient.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const {auditOne}=require("./f368-first-exit-audit.cjs");
const {allow}=graph(),cap=100000;
const finiteImage=image(allow,cap);
A.equal(commonWord(finiteImage,complement(allow)),null);
const stall=minimize(specialize({t:[[0,0,0]],a:[false]},cap));
const acceptingStop=minimize(product(allow,stall,(a,b)=>a&&b));
function shortest(d){
 const todo=[[0,""]],seen=new Set();
 for(const [p,w] of todo){
  if(seen.has(p))continue;
  seen.add(p);
  if(d.a[p])return w;
  for(let b=0;b<3;b++)todo.push([d.t[p][b],w+ALPH[b]]);
 }
 return null;
}
const residual=shortest(acceptingStop);
A.equal(residual,"10110101#0011");
const c=decoder(residual);
const raw=tape(c.x,c.L,c.R);
for(let i=0;i<19;++i)A(transition(raw));
A.deepEqual(sides(raw),{x:"1",L:"",R:"10101110101"});
A.equal(raw.q,3);A(!transition(raw));
const seed={x:"0",L:"",R:"101"};
function selectedRoot(u){
 let i=0,v="";
 while(u.R[i]==="1"){v=u.R[i+1]??"0";i+=2;}
 A(i>=4);
 return u.R.slice(i+1).includes("1")?"explicit":v==="1"?"delimiter0":"data0";
}
let u=seed,t=7,cuts=0;
const roots={explicit:0,delimiter0:0,data0:0};
while(t<1273215){
 A(accept(allow,encode(u.x,u.L,u.R)));
 const e=auditOne(u,false);
 A(!e.p.hit);
 if(t+e.p.clock>1273215)break;
 const lit=auditOne(u,true);
 roots[selectedRoot(u)]++;
 t+=lit.p.clock;u=lit.p;cuts++;
}
A.equal(Object.values(roots).reduce((a,b)=>a+b,0),cuts);
const {nfa,determinize}=require("./f368-regular-quotient.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const cyl=nfa(cap),q0=cyl.id(),q1=cyl.id();
cyl.edge(q0,residual,q1);cyl.a[q1]=true;
for(const b of ["0","1"])cyl.edge(q1,b,q1);
const shortRay=minimize(product(allow,determinize(cyl,[q0],cap),(a,b)=>a&&b));
const shortPre=exactPre(shortRay,allow,cap);
A(!shortPre.dfa.a.some(Boolean));
for(let n=0;n<12;n++)for(let m=0;m<12;m++){
 const R="101"+"011101".repeat(n)+"01".repeat(3*m+2)+"101";
 for(const L of ["1","10101","111111","100000001"])A(!accept(allow,encode("0",L,R)));
}
console.log(JSON.stringify({allowedStates:allow.t.length,imageStates:finiteImage.t.length,
  residualStopStates:acceptingStop.t.length,shortestResidual:residual,residualDefinedMoves:19,
  blankPrefixLiteralCuts:cuts,literalRootCases:roots,shortResidualRayStates:shortRay.t.length,shortResidualAllowedPreimageEmpty:true,lastPrimitiveStep:t,
  finalPPreparedAudits:12*12*4,blankTapeVerdict:false}));
