"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides,sweep}=require("./f368-two-sweep.cjs");
const {right9}=require("./f368-outer-preimage.cjs");
const {next}=require("./f368-thin-gate.cjs");
const P="101",Q="011",B=Q+P,TSTART="10110";
const trim=w=>w.replace(/0+$/,"");
const At="01",Wt="1101",FIVE=At+At+Wt+At+At;
function replay(L,R,n){
 const c=tape("0",L,R);
 for(let j=0;j<n;j++)A(transition(c));
 A.equal(c.q,0);return sides(c);
}
function tok(R){
 let t="";
 for(let i=3;i<R.length;){
  const a=R[i]==="0"?"A":R[i+1]==="1"?"W":"P";
  t+=a;i+=a==="A"?2:a==="W"?4:3;
 }
 return t;
}
function emptyOut(n,R){
 const odd=n%2===1,m=Math.floor((n-1)/2);
 const output=P+B.repeat(odd?1:2)+At.repeat(odd?3:2)+FIVE.repeat(m)+At.repeat(2)+R;
 return {ticks:56*m+(odd?73:75),x:"0",L:"",R:trim(output)};
}
let exact=0;
for(let n=1;n<80;n++)for(const R of ["","1","10110101","00001101",Wt+At.repeat(9),At+"00"+Wt+P]){
 const a=emptyOut(n,R),{ticks,...want}=a;
 A.deepEqual(replay("",P+B.repeat(n)+P+R,ticks),want);
 exact++;
}
const mixPrefix=P+B+At.repeat(2)+P;
for(const R of ["","1","10110101","00001101",Wt+At.repeat(9),At+"00"+Wt+P]){
 A.deepEqual(replay("",mixPrefix+R,27),{x:"0",L:"10101",R:trim(P+B+At+R)});
 A.deepEqual(replay("",mixPrefix+Wt+R,27),{x:"0",L:"10101",R:trim(P+B+B+R)});
}
let cycleChecks=0;
for(let g=0;g<40;g++)for(const b of ["0","1"])for(const S of ["","01","011101","01011101","01000001101"]){
 const gs=Array.from({length:g},(_,j)=>(j+g)%3===0?"0":"1");
 const L="0"+b+gs.map(z=>"01010"+z).join("")+"101010";
 const ticks=9+(b==="1"?5:7)+gs.reduce((t,z)=>t+(z==="1"?8:10),0)+57;
 A.deepEqual(replay(L,"1011"+S,ticks),{x:"0",L:"10101",R:trim(P+B.repeat(gs.length+2)+S)});
 cycleChecks++;
}
function H(s){
 let digits="",i=0;
 while(i<s.length&&!s.slice(i).startsWith(P)){
  if(s.slice(i).startsWith(At)){digits+="0";i+=2;}
  else if(s.slice(i).startsWith(Wt)){digits+="10";i+=4;}
  else throw Error(s.slice(i));
 }
 return [...digits].reverse().reduce((q,b)=>next(next(q,"0"),b==="1"?"0":"1"),"QP:");
}
const parsed=[];
let u={x:"0",L:"",R:P};
let birthSource=null;
for(let i=0;i<73000;i++){
 A(!u.hit);
 if(i===9147){
  A(u.R.startsWith(TSTART)&&u.x==="0"&&u.L[0]==="0");
  const b=u.L[1];let L=u.L.slice(2), gs=[];
  while(L.startsWith("01010")&&L.length>=6){gs.push(L[5]);L=L.slice(6);}
  A.equal(L,"10101");
  const S=u.R.slice(4);
  const ticks=9+(b==="1"?5:7)+gs.reduce((t,z)=>t+(z==="1"?8:10),0)+57;
  A.equal(ticks,213);
  const v=replay(u.L,u.R,ticks);
  A.deepEqual(v,{x:"0",L:"10101",R:P+B.repeat(gs.length+2)+S});
  birthSource={index:i,groups:gs.length,zeroGroups:gs.filter(x=>x==="0").length,ticks,tag:H(S)};
  A(["QP:","QP:01","P:0"].includes(birthSource.tag));
 }
 if(!u.R.startsWith(TSTART)&&tok(u.R).includes("P")){
  A(right9(u.R));
  const tags=tok(u.R);
  A.equal(tags.split("P").length,2);
  let r=u.R.slice(3), n=0;
  while(r.startsWith(B)){r=r.slice(B.length);n++;}
  if(r.startsWith(P)&&n>=1){
   if(u.L===""){
    const {ticks,...want}=emptyOut(n,r.slice(P.length));
    A.deepEqual(replay(u.L,u.R,ticks),want);
    parsed.push({i,n,kind:"empty reset",ticks});
   }else{
    A.equal(u.L,"10101");
    A(n%2===0);
    const ticks=6*n+12+44*((n-2)/2)+51;
    const p=replay(u.L,u.R,ticks);
    A.equal(p.L,"0101");
    A(!tok(p.R).includes("P"));
    parsed.push({i,n,kind:"seam reset",ticks});
   }
  } else {
   A.equal(i,9149);
   A.equal(u.L,"");A(u.R.startsWith(mixPrefix+Wt));
   const tail=u.R.slice((mixPrefix+Wt).length);
   A.equal(H(tail),"QP:");
   const v=replay(u.L,u.R,27);
   A.deepEqual(v,{x:"0",L:"10101",R:P+B+B+tail});
   parsed.push({i,kind:"mixed birth",ticks:27,tag:H(tail)});
  }
 }
 u=sweep(u.x,u.L,u.R);
}
A.equal(parsed.length,9);A.equal(parsed.filter(x=>x.kind==="empty reset").length,5);
console.log(JSON.stringify({exact,cycleChecks,birthSource,parsed}));
