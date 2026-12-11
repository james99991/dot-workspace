"use strict";
// Independent executable transcription of Cryptids' pair-stack drain.
// All pair coordinates here are normalized (left separator mod 2,
// right separator mod 3). The clock counts defined primitive moves.
const A=require("node:assert/strict");
const {transition,prepare,preparedCylinder}=require("./f368-replay.cjs");
const P0=[0,0],P1=[0,1],P2=[0,2];
const bump=(L,n)=>L.length?[[L[0][0]+n,L[0][1]],...L.slice(1)]:[];
function drain(m,T,L,R,clock=0,cap=1000000){
 T=[...T];R=[...R];
 let steps=0;
 const stop=(kind,tag,outR=R,outL=L)=>({kind,tag,clock,R:outR,L:outL,steps});
 while(++steps<=cap){
  if(m==="A"){
   if(R[0]===null)return stop("open","unknown-right");
   if(!R.length){clock+=4;m="D";continue;}
   const [a,b]=R.shift();
   if(a>0){R.unshift([a-1,b]);clock+=4;m="D";continue;}
   if(b===0){T.unshift(0);clock+=2;continue;}
   if(b===1){T.unshift(0);clock+=4;m="D";continue;}
   A.equal(b,2);T.unshift(2);clock+=4;continue;
  }
  const t=T.shift();
  if(m==="D"){
   if(t===undefined||t===1){clock+=3;return stop("halt",t===1?"Dt1":"Dnil");}
   if(t===0){R.unshift(P0);clock+=2;m="F1";continue;}
   A.equal(t,2);T.unshift(0,1);clock+=7;m="A";continue;
  }
  if(m==="F1"){
   if(t===undefined){R.unshift(P0);clock+=12;return stop("return","BR2");}
   if(t===1){T.unshift(0,0);clock+=15;m="A";continue;}
   if(t===2){clock+=15;m="F";continue;}
   A.equal(t,0);
   const v=T.shift();R.unshift(P2);
   if(v===undefined){clock+=11;return stop("return","AR",R,bump(L,3));}
   if(v===0){clock+=6;m="D";continue;}
   if(v===1){clock+=8;m="B";continue;}
   A.equal(v,2);T.unshift(0);clock+=8;m="D";continue;
  }
  if(m==="F"){
   if(t===undefined){clock+=13;return stop("halt","Fnil");}
   if(t===0){R.unshift(P0);clock+=12;continue;}
   if(t===1){R.unshift(P1,P0,P0);clock+=12;m="F1";continue;}
   A.equal(t,2);R.unshift(P2,P0,P0);clock+=15;m="D";continue;
  }
  A.equal(m,"B");
  if(t===undefined){R.unshift(P1,P0);clock+=18;return stop("return","AL");}
  R.unshift(P1);
  if(t===0){clock+=3;m="D";continue;}
  if(t===1){clock+=5;continue;}
  A.equal(t,2);T.unshift(0);clock+=5;m="D";
 }
 return stop("open","budget");
}
function alOddZero(L,R){return drain("A",[],L,R,2);}
function bits(pairs){return pairs.map(([a,b])=>"0".repeat(a+1)+"1".repeat(b+1)).join("");}
const kMode={AR:[0,"","","R"],CR:[2,"","","R"],AL:[0,"","1","L"],
 FL:[5,"1","","L"],BR1:[1,"1","1","R"],BR2:[1,"11","1","R"],
 BR3:[1,"111","1","R"]};
function tape(m,L,R){
 const [q,l,r,dir]=kMode[m],ones=new Set();
 const bitL=l+bits(L),bitR=r+bits(R);
 for(let i=0;i<bitL.length;i++)if(bitL[i]==="1")ones.add(-i-1);
 for(let i=0;i<bitR.length;i++)if(bitR[i]==="1")ones.add(i);
 return {q,head:dir==="L"?-1:0,ones,ticks:0};
}
function verify(L,R){
 const out=alOddZero(L,R);
 A.notEqual(out.kind,"open");
 const s=tape("AL",[P1,...L],R);
 for(let i=0;i<out.clock;i++)A(transition(s));
 if(out.kind==="halt"){
  A(s.q===3&&s.ones.has(s.head)&&!transition(s));
 }else{
  const c=tape(out.tag,out.L,out.R);
  A.equal(s.q,c.q);A.equal(s.ones.size,c.ones.size);
  for(const a of c.ones)A(s.ones.has(a-c.head+s.head));
 }
 return out;
}
const zeroes=n=>Array(n).fill(P0);
function basicWord(n,delim,right){return [...zeroes(n),...(delim?[delim,...right]:[])];}
function oneMarked(m,n,delim,right){return [...zeroes(m),P2,...basicWord(n,delim,right)];}
function noMarkerCut(n,delim){
 const N=delim&&delim[0]===0&&delim[1]===1?n+1:n;
 return ["Dnil","BR2","AR"][N%3];
}
// After the delimiter and initial t0 reduction, mode D sees
// t2 at residue 0 (requires more tape), F sees t0^m at residue 1,
// or D sees t0^(m+1) at residue 2.
function oneMarkerCut(m,n,delim){
 const N=delim&&delim[0]===0&&delim[1]===1?n+1:n;
 return ["open","Fnil",noMarkerCut(m+1,null)][N%3];
}
function decode(s,start,dir,maxB,remaining){
 let i=start,seen=0;
 const result=[];
 while(seen<remaining){
  let a=0,b=0;
  while(!s.ones.has(i)){
   i+=dir;a++;
   if(a>10000)return null;
  }
  while(s.ones.has(i)){i+=dir;b++;seen++;}
  if(!a||b>maxB)return null;
  result.push([a-1,b-1]);
 }
 return result;
}
// Only decode after the four exposed cells match AL's (0,1) head.
// Return the literal drain witness without perturbing the input state.
function locateAL(s){
 const h=s.head,one=i=>s.ones.has(h+i);
 if(s.q!==0||one(0)||!one(-1)||!one(-2)||!one(1)||one(-3))return null;
 let l=0,r=0;
 for(const i of s.ones)i<h?l++:r++;
 const L=decode(s,h-3,-1,2,l-2),R=decode(s,h+2,1,3,r-1);
 return L&&R?{L,R}:null;
}
function rawTrigger(s){
 const one=i=>s.ones.has(s.head+i);
 const q=(s.q===2&&!one(0))||(s.q===5&&one(0));
 return q&&!one(-1)&&!one(-2)&&one(-3)&&one(-4);
}
function gateCount(s){
 if(s.q!==2||s.ones.has(s.head))return null;
 const one=j=>s.ones.has(s.head-j);
 for(let k=0;;k++){
  if(one(3*k+1))return k;
  if(one(3*k+2)||!one(3*k+3))return null;
 }
}
function auditGate(){
 let checks=0;
 for(let k=0;k<=256;k++)for(let r=0;r<4;r++){
  const ones=new Set();
  for(let i=0;i<k;i++)ones.add(-3*i-3);
  ones.add(-3*k-1);
  if(r&1){ones.add(1);ones.add(3);}
  if(r&2){ones.add(-3*k-2);ones.add(-3*k-9);}
  const s={head:0,q:2,ones,ticks:0};
  A.equal(gateCount(s),k);
  for(let j=0;j<1+3*k;j++)A(transition(s));
  A(s.q===3&&s.ones.has(s.head)&&!transition(s));checks++;
 }
 return checks;
}
function auditRaw(){
 let seen=0,total=0;
 for(let q=0;q<6;q++)for(let m=0;m<512;m++){
  const ones=new Set();
  for(let i=0;i<9;i++)if(m&(1<<i))ones.add(i-4);
  const s={head:0,q,ones,ticks:0},pred=rawTrigger(s);
  for(let n=0;n<4;n++)if(!transition(s))break;
  const four=s.ticks===4&&s.q===3&&s.ones.has(s.head);
  A.equal(four,pred);
  if(four)seen++;total++;
 }
 return {checked:total,exactWindows:seen};
}
function audit(){
 let universal=0,marked=0,open=0,literal=0;
 const trailers=[[],[[0,0]],[[1,2],[0,2]],[[0,2],[2,1],[0,1]]];
 for(let n=0;n<128;n++)for(const delim of [null,[0,1],[1,0],[2,1],[3,2]])for(const right of trailers){
  const exp=noMarkerCut(n,delim),out=verify([[3,1],[0,0]],basicWord(n,delim,right));
  A.equal(out.tag,exp);universal++;literal++;
  if(delim){const O=alOddZero([],basicWord(n,delim,[null]));A.equal(O.tag,exp);}
 }
 for(let m=0;m<21;m++)for(let n=0;n<23;n++)for(const delim of [null,[0,1],[1,0],[2,1],[3,2]])for(const right of trailers){
  const exp=oneMarkerCut(m,n,delim),out=verify([[0,1]],oneMarked(m,n,delim,right));
  if(exp!=="open"){A.equal(out.tag,exp);marked++;}
  else open++;
  literal++;
 }
 let x=0x9e3779b9;
 const rand=n=>{x=(Math.imul(x,1664525)+1013904223)|0;return (x>>>8)%n;};
 const counts={};
 for(let i=0;i<4096;i++){
  const R=Array.from({length:rand(20)},()=>[rand(8),rand(3)]),L=Array.from({length:rand(5)},()=>[rand(6),rand(2)]);
  const q=verify(L,R);counts[q.tag]=(counts[q.tag]??0)+1;literal++;
 }
 const paths=[null,"1110"+"1".repeat(222)+"0"+"1".repeat(303)+"0"];
 const probes=[];
 for(const p of paths){
  const s=p===null?{q:0,head:0,ones:new Set(),ticks:0}:prepare(preparedCylinder(p),"");
  let nextAL=0,rawTriggers=0,gate=null;
  const ring=Array(5);
  const R={},cap=p===null?1273215:14978809;
  while(s.ticks<cap){
   const k=gateCount(s);
   if(k!==null){A(gate===null);gate={at:s.ticks,k,head:s.head,haltAt:s.ticks+1+3*k};}
   const hit=rawTrigger(s);
   if(hit){rawTriggers++;ring[s.ticks%5]={at:s.ticks,q:s.q,head:s.head};}
   else ring[s.ticks%5]=null;
   if(s.ticks>=nextAL){
    const t=locateAL(s);
    if(t){const q=alOddZero(t.L,t.R);A.notEqual(q.kind,"open");
     R[q.tag]=(R[q.tag]??0)+1;nextAL=s.ticks+q.clock;
     if(q.kind==="halt")R.haltAt=s.ticks+q.clock;
    }
   }
   if(!transition(s))break;
  }
  const stopped=s.q===3&&s.ones.has(s.head);
  const start=stopped?ring[(s.ticks-4)%5]:null;
  if(stopped)A(start&&start.at===s.ticks-4&&gate&&gate.haltAt===s.ticks);
  probes.push({input:p===null?"actual blank":"prepared fatal",ordinaryMoves:s.ticks,
   drains:R,rawTriggers,stopped,start,gate});
 }
 console.log(JSON.stringify({model:"F368 pair-stack local drain; not a blank-tape verdict",
  universal,marked,markedNeedsFurtherDrain:open,literal,counts,raw:auditRaw(),oneSidedExactClocks:auditGate(),probes}));
}
if(require.main===module)audit();
module.exports={drain,alOddZero,noMarkerCut,oneMarkerCut,verify,locateAL};
