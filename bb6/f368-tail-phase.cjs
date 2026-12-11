"use strict";
const A=require("node:assert/strict");
const {next}=require("./f368-thin-gate.cjs");
const {transition}=require("./f368-replay.cjs");
const {sweep,tape,sides}=require("./f368-two-sweep.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const {right9}=require("./f368-outer-preimage.cjs");
const P="101",Q="011",AW=Q+P,TSTART="10110";
const at=(s,i)=>s[i]??"0",trim=s=>s.replace(/0+$/,"");
const rev=s=>[...s].reverse().join("");
const start="QP:";
const OK=new Set(["QP:","QP:01","P:0"]);
const states=[...OK,"QP:00","P:1","escape"];
const pair=(q,b)=>next(next(q,"0"),b);
const row=(q,w)=>[...w].reduce((s,b)=>pair(s,b),q);
function summary(S){
 let ds="";
 S=trim(S);
 while(S!==""&&!S.startsWith(P)){
  if(S.startsWith("01")){ds+="0";S=S.slice(2);}
  else {A(S.startsWith("1101"),S);ds+="10";S=S.slice(4);}
 }
 return row(start,rev(ds).replace(/[01]/g,b=>b==="1"?"0":"1"));
}
function exactTag(x,R){
 let bits="";
 for(let i=0;at(R,i)==="1";i+=2){bits=(x==="0"?"1":"0")+bits;x=at(R,i+1);}
 return row(start,bits);
}
function packets(x,L,R){
 let pool="",i=0;
 while(at(R,i)==="1"){
  pool=(x==="1"?"00":"01")+pool;x=at(R,i+1);i+=2;
 }
 const S=R.slice(i),W=pool+L;
 let j=0,E="";
 for(;;){
  const u=at(W,j)+at(W,j+1)+at(W,j+2);
  if(u==="010"){j+=3;E=P+E;}
  else if(u.startsWith("10")){j+=3;E=Q+E;}
  else return {E,S,last:u};
 }
}
function pairs01(L){let n=0;while(L.slice(2*n,2*n+2)==="01")n++;return n;}
function rawAt(v,k){
 const c=tape(v.x,v.L,v.R);
 for(let i=0;i<k;i++)A(transition(c));
 return c;
}
function audit(){
 for(let m=0;m<257;m++)for(const s of states){
  A.equal(!["escape","QP:01"].includes(row(s,"101".repeat(m)+"11")),OK.has(s));
 }
 const births={wideEmpty:0,thinBreak:0,thinInherited:0}, tags={}, badInputs={}, badRestartOutputs={}, badHead0={};
 let previous=null;
 const badWideRep={empty:0,threePairs:0,other:0};
 let u={x:"0",L:"",R:"101"},clock=7,batch=0,restarts=0,unsafeRestarts=0,guardCases=0,repaired=0;
 for(let i=0;i<73000;i++){
  const p=sweep(u.x,u.L,u.R);
  A(!p.hit);A(right9(u.R));
  if(!p.R.startsWith(TSTART)&&p.L.startsWith("1")){
   A(p.x==="0"&&p.reason==="F0");
   const {E,S}=packets(u.x,u.L,u.R);
   A.equal(trim(P+E+S),p.R);
   let G=E,m=0;
   while(G.startsWith(AW)){G=G.slice(6);m++;}
   if(G!==""){
    A(G.startsWith(P)||G.startsWith(Q+Q));
    A(u.R.startsWith(TSTART));
    births.thinBreak++;
   }else if(trim(S)===""){
    A(!u.R.startsWith(TSTART));births.wideEmpty++;
   }else{
    if(u.R.startsWith(TSTART))births.thinInherited++;else { births.wideInherited=(births.wideInherited??0)+1; console.log(JSON.stringify({cross:i,x:u.x,R:u.R.slice(0,40),S:S.slice(0,30),E:E.slice(0,30),m,tag:summary(S)})); }
   }
   const tag=summary(G+S);
   A(OK.has(tag));A.equal(row(tag,"101".repeat(m)+"11"),exactTag(p.x,p.R));
   tags[tag]=(tags[tag]??0)+1;
  }
  if(u.R.startsWith(TSTART)){
   const S=u.R.slice(4), H=summary(S);
   if(!OK.has(H)){
    const k=[H,u.x,p.R.startsWith(TSTART)?"thin":"wide",p.L.startsWith("1")?"seam":"noSeam"].join("/");
    badInputs[k]=(badInputs[k]??0)+1;
    if(u.x==="0"){
     const p0=previous===null?"initial":!previous.R.startsWith(TSTART)?"wide":previous.x==="1"?"pop1":"other0";
     const key=[H,p0,u.L===""?"empty":u.L.slice(0,6),p.R.startsWith(TSTART)?"thin":"wide"].join("/");
     if(!badHead0[key])badHead0[key]={count:0,i,clock,L:u.L.slice(0,25),R:u.R.slice(0,30)};
     badHead0[key].count++;
     if(!p.R.startsWith(TSTART)){
      if(u.L===""){ A(p.L===""&&p.clock===19);badWideRep.empty++; }
      else if(u.L==="010101"){ A(p.L===""&&p.clock===27);badWideRep.threePairs++; }
      else badWideRep.other++;
     }
    }
   }
   if(u.x==="1"&&u.L.startsWith("01")){
    const r=pairs01(u.L);
    A.equal(p.clock,12);A(p.R.startsWith(TSTART));
    A.equal(p.R,"1011"+"01"+S);
    A.equal(row(H,"1".repeat(r)),row(summary(p.R.slice(4)),"1".repeat(r-1)));
    batch++;
   }
   if(u.x==="0"&&at(u.L,0)==="0"){
    let j=2,g=0;
    while(at(u.L,j)+at(u.L,j+1)+at(u.L,j+2)+at(u.L,j+3)+at(u.L,j+4)==="01010"){j+=6;g++;}
    const bits=Array.from({length:6},(_,k)=>at(u.L,j+k)).join("");
    if(bits.startsWith("01000")){
     const m=g+1;
     A.equal(p.R,trim("1011"+"01"+AW.repeat(m)+S));
     A.equal(p.clock,9+(at(u.L,1)==="1"?5:7)+Array.from({length:g},(_,k)=>at(u.L,2+6*k+5)==="1"?8:10).reduce((a,b)=>a+b,0)+6);
     A.equal(summary(p.R.slice(4)),row(H,"101".repeat(m)+"1"));
     if(OK.has(H)){guardCases++;if(H==="QP:01"){
      unsafeRestarts++;
      const cls=[p.x,at(p.L,0),at(p.L,1)].join("");
      badRestartOutputs[cls]=(badRestartOutputs[cls]??0)+1;
      A.equal(cls,"101");
      const y=sweep(p.x,p.L,p.R);
      A.equal(y.clock,12);A.equal(summary(y.R.slice(4)),"QP:");
      repaired++;
     }}
     restarts++;
    }
   }
  }
  previous=u;u=p;clock+=p.clock;
 }
 const a={x:"1",L:"00000001",R:"101101"},b={x:"0",L:"000001",R:"10110101101"};
 for(const [t,k,L,R,x] of [
  [a,12,"000001","10110101","0"],[a,31,"1","1010111010101","0"],
  [a,60,"101011","101011101","0"],[b,19,"1","1010111010101101","0"]]){
  const c=rawAt(t,k);A.equal(c.q,0);A.deepEqual(sides(c),{x,L,R});
 }
 const stop=rawAt(b,88);A(stop.q===3&&stop.ones.has(stop.head)&&!transition(stop));
 // Replay one newly isolated exceptional F/P restart; tag QP:01 is
 // safe before the restart and P:1 afterward.
 const e={x:"0",L:"00010001",R:"101101"},f=sweep(e.x,e.L,e.R);
 A.equal(f.clock,22);A.equal(summary(e.R.slice(4)),"QP:01");
 A.equal(summary(f.R.slice(4)),"P:1");
 A.deepEqual(sides(rawAt(e,22)),{x:f.x,L:f.L,R:f.R});
 console.log(JSON.stringify({clock,births,tags,batch,restarts,guardCases,unsafeRestarts,repaired,badInputs,badRestartOutputs,badHead0,badWideRep,
  prepared:{a,wideAt31:true,adjacentAt60:true,b,haltAt88:true,exceptional:{e,f:{x:f.x,L:f.L,R:f.R,clock:f.clock}}}}));
}
if(require.main===module)audit();
