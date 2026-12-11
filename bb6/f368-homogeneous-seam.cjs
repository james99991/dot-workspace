"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides,sweep}=require("./f368-two-sweep.cjs");
const trim=s=>s.replace(/0+$/,"");
const P="101",QP="011101";
const adv="101110101010", even="1010101110101010",odd="10110101010";
function exact({x,L,R},t) {
 const c=tape(x,L,R);
 for(let i=0;i<t;i++)A(transition(c));
 return {q:c.q,tape:sides(c)};
}
function predict(n,sep,L,tail){
 const k=Math.floor((n-1)/2);
 const r=adv.repeat(k)+(sep?"101"+tail:"10");
 const boot=6*n+(sep?12:14);
 if(n%2===0) return {clock:boot+44*k+51,q:0,tape:{x:"0",L:trim(L),R:trim(even+r)}};
 A(L.startsWith("0"));
 return {clock:boot+44*k+36,q:3,tape:{x:"0",L:trim(L.slice(1)),R:trim(odd+r)}};
}
let cases=0, moves=0;
for(let n=1;n<=52;n++) for(const sep of [false,true]) for(const tail of ["","1","101000111","01110110101","00000000001"]){
 if(!sep&&tail!=="")continue;
 for(let j=0;j<20;j++){
  const L="0"+((j*683+397)%1024).toString(2).padStart(10,"0");
  const u={x:"0",L:"1"+L,R:P+QP.repeat(n)+(sep?P+tail:"")};
  const expect=predict(n,sep,L,tail);
  A.deepEqual(exact(u,expect.clock),{q:expect.q,tape:expect.tape});
  if(n%2){
   const a=predict(n,sep,"0101",tail);
   A.deepEqual(exact({...u,L:"10101"},a.clock+8),
    {q:0,tape:{x:"0",L:"",R:P+"011"+a.tape.R}});
  }
  cases++;moves+=expect.clock;
 }
}
let u={x:"0",L:"",R:P};
const observed={evenEOF:0,oddEOF:0,evenSep:0,oddSep:0,other:0,evenThenWide:0};
const starts=[];
let inSeam=false, mixed=false, mixedStamps=0, homogeneousStamps=0;
const mixedCases=new Set();
let seamIndex=-1;
for(let i=0;i<73000;i++){
 A(!u.hit);
 if(!u.R.startsWith("10110"))inSeam=false;
 if(u.x==="0"&&u.L.startsWith("1")&&!u.R.startsWith("10110")){
  let r=u.R.slice(3),n=0;
  while(r.startsWith(QP)){ r=r.slice(6); n++; }
  const sep=r.startsWith(P);
  mixed=!n||(r!==""&&!sep); inSeam=true; seamIndex=i;
  if(mixed){ observed.other++; }
  else {
   observed[(n%2?"odd":"even")+(sep?"Sep":"EOF")]++;
   const e=predict(n,sep,u.L.slice(1),sep?r.slice(3):"");
   A.deepEqual(exact(u,e.clock),{q:e.q,tape:e.tape});
   const q=n%2&&u.L==="10101"?exact(u,e.clock+8):{q:e.q,tape:e.tape};
   if(n%2===0){
    A(q.q===0&&!q.tape.R.startsWith("10110")&&q.tape.L===u.L.slice(1));
    observed.evenThenWide++;
   }
   starts.push({i,n,sep,coveredTo:q.q===0?"wide A0":"D0"});
  }
 }
 if(inSeam&&u.x==="1"&&u.R.startsWith("10110")&&u.L.startsWith("010001010001")){
  const t={x:"1",L:u.L.slice(12),R:"10110"+adv+u.R.slice(5)};
  A.deepEqual(exact(u,44),{q:0,tape:t});
  if(mixed){mixedStamps++;mixedCases.add(seamIndex);} else homogeneousStamps++;
  u=t;i+=2;continue;
 }
 u=sweep(u.x,u.L,u.R);
}
A.deepEqual(observed,{evenEOF:2,oddEOF:1,evenSep:3,oddSep:0,other:20,evenThenWide:5});
A.equal(mixedCases.size,20);
A.equal(mixedStamps,390);
A.equal(homogeneousStamps,19);
console.log(JSON.stringify({cases,moves,observed,starts,mixedCases:mixedCases.size,mixedStamps,homogeneousStamps}));
