"use strict";
const A=require("node:assert/strict");
const {right9,guardedCandidate,commonWord,encode,decoder,specialize,minimize,accept}=require("./f368-outer-preimage.cjs");
const {transition}=require("./f368-replay.cjs");
const {sweep,tape,sides}=require("./f368-two-sweep.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const at=(s,i)=>s[i]??"0";
const trim=s=>s.replace(/0+$/,"");
function bank(x,R){
 const v=[];
 for(let i=0;at(R,i)==="1";i+=2){v.push(x==="0"?"1":"0");x=at(R,i+1);}
 return v.reverse().join("");
}
function rawRun(x,L,R,N){
 const c=tape(x,L,R);
 for(let i=0;i<N;i++)A(transition(c));
 return c;
}
function audit(){
 let n=0,stops=0;
 for(let r=0;r<4096;r++){
  const R=trim("101"+r.toString(2).padStart(12,"0"));
  if(!right9(R))continue;
  for(const x of ["0","1"])for(let l=0;l<128;l++){
   const L=trim(l.toString(2).padStart(7,"0")),bits=bank(x,R);
   A.equal(bits[0],"1");
   const cs=x==="1"?bits.slice(0,-1):bits;
   A(!cs.includes("00")&&!cs.includes("010"));
   const z=sweep(x,L,R),c=rawRun(x,L,R,z.clock);
   A.deepEqual(sides(c),{x:z.x,L:z.L,R:z.R});
   if(z.hit){
    A(c.q===3&&c.ones.has(c.head)&&!transition(c));stops++;
   }else{A(c.q===0);A(right9(z.R));}
   n++;
  }
 }
 const c9=guardedCandidate(true,2),c10=guardedCandidate(true,3),c11=guardedCandidate(true,4),c12=guardedCandidate(true,5);
 let u={x:"0",L:"",R:"101"},wide=0,seams=0,rootClock=7;
 for(let i=0;i<73000;i++){
  A(right9(u.R));
  const bits=bank(u.x,u.R),cs=u.x==="1"?bits.slice(0,-1):bits;
  A.equal(bits[0],"1");A(!cs.includes("00")&&!cs.includes("010"));
  if(!u.R.startsWith("10110")){
   wide++;if(u.L.startsWith("1"))seams++;
   A(accept(c9,encode(u.x,u.L,u.R)));
   A(accept(c10,encode(u.x,u.L,u.R)));
   A(accept(c11,encode(u.x,u.L,u.R)));
   A(accept(c12,encode(u.x,u.L,u.R)));
  }
  u=sweep(u.x,u.L,u.R);A(!u.hit);rootClock+=u.clock;
 }
 const source={x:"0",L:"1",R:"1010111010101101"};
 const p=episode(source.x,source.L,source.R),q=episode(p.x,p.L,p.R);
 A(accept(c9,encode(source.x,source.L,source.R)));
 A(!accept(c10,encode(source.x,source.L,source.R)));
 A.deepEqual([p.x,p.L,p.R,p.clock,p.hit],["0","101011","10101110101",27,false]);
 A(q.hit);A.equal(p.clock+q.clock,69);
 const w=rawRun(source.x,source.L,source.R,27);
 A.deepEqual(sides(w),{x:p.x,L:p.L,R:p.R});
 const stop=rawRun(source.x,source.L,source.R,69);
 A(stop.q===3&&stop.ones.has(stop.head)&&!transition(stop));
 let d={t:[[0,0,0]],a:[false]},minima=[];
 for(let k=1;k<=4;k++){
  d=minimize(specialize(d,180000));
  for(const [type,df] of [["right9",c9],["seam101",c10],["leftend",c11],["seamdeep",c12]]){
   const word=commonWord(d,df);
   let data=null;
   if(word!==null){
    const t=decoder(word);let z=t,clock=0,count=0;
    while(count<k&&!z.hit){z=episode(z.x,z.L,z.R);clock+=z.clock;count++;}
    A(z.hit);
    const r=rawRun(t.x,t.L,t.R,clock);
    A(r.q===3&&r.ones.has(r.head)&&!transition(r));
    data={...t,clock,count};
   }
   minima.push({k,type,states:df.t.length,data});
  }
 }
 console.log(JSON.stringify({n,stops,root:{wide,seams,rootClock},prepared:{...source,firstReturn:27,stop:69},minima}));
}
if(require.main===module)audit();
