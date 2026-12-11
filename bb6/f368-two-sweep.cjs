"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const trim=s=>s.replace(/0+$/,""),at=(s,i)=>s[i]??"0";
function gate(L) {
 for(let i=0;;i+=3){
  const u=at(L,i)+at(L,i+1)+at(L,i+2);
  if(u==="011")return true;
  if(u!=="010"&&u!=="100"&&u!=="101")return false;
 }
}
function sweep(x,L,R,normalize=true){
 const L0=L;
 let n=0,B=[],i=0,k=0,clock=0,Lnext=x,Rnext=R;
 while(at(R,i)==="1"){
  B.push((Lnext==="1")?"0":"1");
  i++;Lnext=at(R,i);i++;n++;
 }
 B.reverse();Rnext=R.slice(i);
 clock=2*n+(Lnext==="1"?2:4);
 while(k+2<n&&B[k]==="1"&&B[k+1]==="1"){
  clock+=B[k+2]==="1"?8:10;
  Rnext="011101"+Rnext;k+=3;
 }
 const rem=B.slice(k),pairs=B.slice(k).map(e=>"0"+e).join("");
 const lstart=pairs+L;
 let Lpos=0,reason,hit=false,meta={n,groups:k/3,rem:rem.join(""),rawPotential:gate(L0)};
 for(;;){
  const u=at(lstart,Lpos)+at(lstart,Lpos+1)+at(lstart,Lpos+2);
  if(u==="011"){clock+=3;Lpos+=3;hit=true;reason="D1";Rnext="101"+Rnext; x="1";break;}
  if(u==="010"){clock+=3;Lpos+=3;Rnext="101"+Rnext;continue;}
  if(u==="100"||u==="101"){clock+=u==="101"?5:7;Lpos+=3;Rnext="011"+Rnext;continue;}
  if(u.startsWith("00")){clock+=3;Lpos+=3;x=u[2];reason="F0";Rnext="101"+Rnext;break;}
  A(u.startsWith("11"));clock+=3;Lpos+=2;x="1";reason="B1";Rnext="1"+Rnext;break;
 }
 let Lout=lstart.slice(Lpos);
 if(hit){
  // F1 has written a 1 immediately rightward of the D head. For a
  // local packet 011, the right stack nearest-first is 101 ++ Rnext_old.
  A.equal(gate(lstart),true);
 }else{
  A.equal(gate(lstart),false);
  if(reason==="B1"){
   Lout="0"+Lout;
   if(normalize&&Rnext.startsWith("1101")){
    clock+=7;x="0";Lout=Lout.slice(1);Rnext="10101"+Rnext.slice(4);
   }
  }
 }
 if(rem.length===0)A.equal(hit,gate(L0));
 if(rem.length===1)A.equal(hit,rem[0]==="1"&&(at(L0,0)==="1"||gate(L0.slice(1))));
 if(rem.length===2)A.equal(hit,rem[0]==="1"&&gate(rem[1]+L0));
 if(rem.length>=3)A.equal(hit,false);
 return {x,L:trim(Lout),R:trim(Rnext),clock,hit,reason,meta};
}
function tape(x,L,R){
 const ones=new Set();
 if(x==="1")ones.add(0);
 for(let i=0;i<L.length;i++)if(L[i]==="1")ones.add(-i-1);
 for(let i=0;i<R.length;i++)if(R[i]==="1")ones.add(i+1);
 return {q:0,ones,head:0,ticks:0};
}
function sides(s){
 let lo=s.head,hi=s.head;
 for(const i of s.ones){if(i<lo)lo=i;if(i>hi)hi=i;}
 let L="",R="";
 for(let i=s.head-1;i>=lo;i--)L+=s.ones.has(i)?"1":"0";
 for(let i=s.head+1;i<=hi;i++)R+=s.ones.has(i)?"1":"0";
 return {L,R,x:s.ones.has(s.head)?"1":"0"};
}
function skipAlternating(u,limit){
 if(u.x!=="1"||!u.R.startsWith("10110"))return null;
 let n=0;
 while(n<limit&&u.L[2*n]==="0"&&u.L[2*n+1]==="1")n++;
 if(!n)return null;
 return {x:"1",L:trim(u.L.slice(2*n)),R:trim("1011"+"01".repeat(n)+u.R.slice(4)),
  clock:12*n,count:n};
}
function audit(){
 let n=0,halt=0,clocks=0; const reasons={};
 const padding=(a,n)=>a.toString(2).padStart(n,"0");
 for(const x of ["0","1"])for(let l=0;l<128;l++)for(let r=0;r<256;r++){
  const L=padding(l,7),R=padding(r,8),s=tape(x,L,R),p=sweep(x,L,R,false);
  for(let i=0;i<p.clock;i++)A(transition(s));
  if(p.hit){A(s.q===3&&s.ones.has(s.head)&&!transition(s));halt++;}
  else A.equal(s.q,0);
  A.deepEqual(sides(s),{L:p.L,R:p.R,x:p.x});
  n++;clocks+=p.clock;reasons[p.reason]=(reasons[p.reason]??0)+1;
 }
 const orig=tape("0","","");
 for(let i=0;i<7;i++)A(transition(orig));
 A.equal(orig.q,0);A.deepEqual(sides(orig),{x:"0",L:"",R:"101"});
 let u=sides(orig),ticks=7,count=0,firstUnsafeLeft=null,maxGroups=0;
 const sums={gateL:0,shiftedGate:0,twoOne:0,twoOneGateRaw:0,oneZero:0,oneOne:0,zero:0,rest:0,closures:0};
 for(;ticks<1273215;count++){
  A(u.R.startsWith("101"));
  if(gate(u.x==="1"?"0"+u.L:"1"+u.L))sums.shiftedGate++;
  if(gate(u.L)){sums.gateL++;if(firstUnsafeLeft===null)firstUnsafeLeft={count,ticks,x:u.x,L:u.L.slice(0,40),R:u.R.slice(0,24)};}
  const p=sweep(u.x,u.L,u.R);
  A(p.meta.n>=2&&!p.hit&&p.R.startsWith("101"));
  maxGroups=Math.max(p.meta.groups,maxGroups);
  if(p.meta.rem.length===0)sums.zero++;
  else if(p.meta.rem.length===1)sums[p.meta.rem==="0"?"oneZero":"oneOne"]++;
  else if(p.meta.rem.length===2&&p.meta.rem[0]==="1"){sums.twoOne++;if(gate(u.L))sums.twoOneGateRaw++;}
  else sums.rest++;
  if(p.reason==="B1")sums.closures++;
  for(let j=0;j<p.clock;j++)A(transition(orig));
  A.equal(orig.q,0);A.deepEqual(sides(orig),{x:p.x,L:p.L,R:p.R});
  ticks+=p.clock;u=p;
 }
 let fast={x:"0",L:"",R:"101"},cursor=0,tickFast=7,jumps=0,skipped=0,longest=0;
 while(cursor<count){
  const skip=skipAlternating(fast,count-cursor),p=skip??sweep(fast.x,fast.L,fast.R);
  if(skip){jumps++;skipped+=skip.count;longest=Math.max(longest,skip.count);}
  else A(!p.hit);
  fast=p;cursor+=skip?.count??1;tickFast+=p.clock;
 }
 A.equal(tickFast,ticks);
 A.deepEqual({L:fast.L,R:fast.R,x:fast.x},{L:u.L,R:u.R,x:u.x});
 const prepared={x:"1",L:"0001011",R:"1011010"};
 A.equal(gate("0"+prepared.L),false);
 const p=sweep(prepared.x,prepared.L,prepared.R),q=sweep(p.x,p.L,p.R);
 A(!p.hit&&gate("1"+p.L)&&q.hit);
 const witness=tape(prepared.x,prepared.L,prepared.R);
 for(let i=0;i<p.clock+q.clock;i++)A(transition(witness));
 A(witness.q===3&&witness.ones.has(witness.head)&&!transition(witness));
 console.log(JSON.stringify({model:"F368 two-sweep model; not a blank-tape verdict",n,halt,clocks,reasons,
 blank:{outerReturns:count,ticks,maxGroups,sums,firstUnsafeLeft,alternatingBatches:{jumps,skipped,longest}},
 preparedGuardCounterexample:{...prepared,firstReturn:p.clock,definedMoves:p.clock+q.clock}}));
}
if(require.main===module)audit();
module.exports={sweep,gate,tape,sides,skipAlternating};
