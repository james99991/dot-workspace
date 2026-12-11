"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {sweep,tape,sides}=require("./f368-two-sweep.cjs");
const {next}=require("./f368-thin-gate.cjs");
const labels=["QP:","QP:01","P:0","P:1","escape"];
const id=[0,1,2,3,4], at=(s,i)=>s[i]??"0";
const f=[0,1].map(b=>labels.map(s=>{
 const t=next(next(s,"0"),String(b));
 return t==="QP:00"?4:labels.indexOf(t);
}));
A.deepEqual(f,[[4,2,3,0,4],[1,3,2,0,4]]);
function select(x,R){
 let row=id;
 for(let i=0;at(R,i)==="1";i+=2){
  row=f[1-Number(x)].map(j=>row[j]); x=at(R,i+1);
 }
 return row[0];
}
function accept(s,L) {
 let i=0;
 while(s!=="hit"&&s!=="escape"){
  A(i<=L.length+9);s=next(s,at(L,i++));
 }
 return s==="hit";
}
function episode(x,L,R){
 let w=sweep(x,L,R);let clock=w.clock, direct=w.hit;
 while(!w.hit&&w.R.startsWith("10110")){
  w=sweep(w.x,w.L,w.R);clock+=w.clock;
 }
 return {...w,direct,clock};
}
function audit(){
 let n=0,direct=0,thin=0;
 for(const x of ["0","1"]) for(let l=0;l<256;l++) for(let r=0;r<256;r++){
  const L=l.toString(2).padStart(8,"0"),R="101"+r.toString(2).padStart(8,"0");
  const p=episode(x,L,R),i=select(x,R);
  A.equal(accept(labels[i],L),p.hit);
  if(x==="1")A.notEqual(i,1);
  n++;if(p.direct)direct++;else if(p.hit)thin++;
 }
 let u={x:"0",L:"",R:"101"},wide=0,seams=0,ct=[0,0,0,0,0],maxSeamPrefix=100;
 let firstDepositedOne=0,groupSeams=0,thinSeams=0;
 for(let i=0;i<73000;i++){
  if(!u.R.startsWith("10110")){
   wide++;const j=select(u.x,u.R);ct[j]++;
   let stop=0;while(at(u.R,stop)==="1")stop+=2;
   if(at(u.R,stop-3)==="0")firstDepositedOne++;
   A(!accept(labels[j],u.L));A.equal(u.x,"0");
   const hasSeam=u.L[0]==="1",L=hasSeam?u.L.slice(1):u.L;
   for(let p=0;p<L.length;p+=2)A.equal(L[p],"0");
   if(hasSeam){
    seams++;A(u.R.startsWith("1010111"));
    let p=0;while(p<maxSeamPrefix&&at(u.R,p)==="101011101011101"[p])p++;
    maxSeamPrefix=p;
   }
  }
  const p=sweep(u.x,u.L,u.R);A(!p.hit);
  if(!p.R.startsWith("10110")&&p.L.startsWith("1")){
   A.equal(p.reason,"F0"); A(p.R.startsWith("101011101"));
   if(u.R.startsWith("10110"))thinSeams++;
   else{A(p.meta.groups>0);groupSeams++;}
  }
  u=p;
 }
 const w={x:"0",L:"",R:"101011100101"},p=sweep(w.x,w.L,w.R),q=sweep(p.x,p.L,p.R);
 A.deepEqual([p.x,p.L,p.R,p.clock,p.hit],["0","10101","1010101",15,false]);
 A(!accept(labels[select(w.x,w.R)],w.L));
 A.equal(select(p.x,p.R),1);A(q.hit);A.equal(p.clock+q.clock,38);
 const raw=tape(w.x,w.L,w.R);
 for(let i=0;i<38;i++){
  A(transition(raw));
  if(i===14)A.deepEqual(sides(raw),{x:p.x,L:p.L,R:p.R});
 }
 A(raw.q===3&&raw.ones.has(raw.head)&&!transition(raw));
 const strong={x:"0",L:"1",R:"101011101111101"};
 const w2=episode(strong.x,strong.L,strong.R), q2=episode(w2.x,w2.L,w2.R);
 A.deepEqual([w2.x,w2.L,w2.R,w2.clock,w2.hit],["0","101011","10101110101",43,false]);
 A(q2.hit); A.equal(w2.clock+q2.clock,85);
 let delim=0;while(at(strong.R,delim)==="1")delim+=2;
 A.equal(at(strong.R,delim-3),"0");
 A(strong.R.startsWith("1010111"));
 const raw2=tape(strong.x,strong.L,strong.R);
 for(let i=0;i<85;i++){
  A(transition(raw2));
  if(i===42)A.deepEqual(sides(raw2),{x:w2.x,L:w2.L,R:w2.R});
 }
 A(raw2.q===3&&raw2.ones.has(raw2.head)&&!transition(raw2));
 // Compute the pre-composition closure of the finite right observer.
 const monoid=[id];
 for(let i=0;i<monoid.length;i++)for(const d of f){
  const row=d.map(j=>monoid[i][j]);
  if(!monoid.some(s=>s.join()===row.join()))monoid.push(row);
 }
 A.equal(monoid.length,110);
 // Prove by exhaustive finite observer transitions (not by a tape cap)
 // that the 4 shortest forced digits for this right prefix exclude state 1.
 let row=id;
 for(const d of [1,1,1,0])row=f[d].map(j=>row[j]);
 A(!row.includes(1));
 console.log(JSON.stringify({n,direct,thin,monoid:monoid.length,forcedPrefixRow:row,
  blankDiagnostic:{wide,seams,ct,matchedSeamPrefix:maxSeamPrefix,firstDepositedOne,groupSeams,thinSeams},
  preparedNextWide:{...w,firstReturn:p.clock,definedMoves:p.clock+q.clock},strongerCounterexample:{...strong,firstReturn:w2.clock,definedMoves:85}}));
}
if(require.main===module)audit();
module.exports={select,accept,episode};
