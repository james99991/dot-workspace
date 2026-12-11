"use strict";
const A=require("node:assert/strict");
const {sweep,tape,sides}=require("./f368-two-sweep.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const {right9}=require("./f368-outer-preimage.cjs");
const {next}=require("./f368-thin-gate.cjs");
const {transition}=require("./f368-replay.cjs");
const at=(s,i)=>s[i]??"0",trim=s=>s.replace(/0+$/,"");
const adjacent=s=>Array.from({length:Math.max(s.length-1,0)},(_,i)=>i).filter(i=>s.slice(i,i+2)==="11");
function track(x,L,R){
 let bank="",v=x,j=0;
 while(at(R,j)==="1"){
  bank=(v==="0"?"01":"00")+bank; v=at(R,j+1); j+=2;
 }
 const whole=bank+L;
 let i=0,mode="N",last="";
 for(;;){
  const u=at(whole,i)+at(whole,i+1)+at(whole,i+2);
  if(u==="010"){i+=3;mode="P";continue;}
  if(u.startsWith("10")){i+=3;mode="Q";continue;}
  if(u==="011"){i+=3;last="D1";break;}
  if(u.startsWith("00")){i+=3;last="F";break;}
  A(u.startsWith("11")&&mode!=="N");i+=2;last="B";break;
 }
 const added=last==="B"&&mode==="Q"?1:0;
 const Lout=trim("0".repeat(added)+whole.slice(i));
 const p=sweep(x,L,R);A.equal(Lout,p.L);A.equal(last==="D1",p.hit);
 const inherited=adjacent(L).map(v=>({from:bank.length+v,to:bank.length+v-i+added}))
   .filter(v=>v.from>=i).map(v=>v.to);
 const seam=bank.length>=2&&x==="0"&&L[0]==="1"&&bank.length-1>=i;
 if(seam)inherited.push(bank.length-1-i+added);
 inherited.sort((a,b)=>a-b);
 A.deepEqual(adjacent(p.L),inherited);
 return {p,bank,i,added,last,mode,whole,seam};
}
function runProbe(){
 let n=0,stops=0,births=0,seamSafe=0;
 const stable=new Map();
 function classifier(bank){let s="QP:";for(const b of bank)s=next(s,b);return s;}
 function pairs(s){for(let i=0;i<s.length;i+=2)if(s[i]!=="0")return false;return true;}
 for(let r=0;r<4096;r++){
  const R=trim("101"+r.toString(2).padStart(12,"0"));
  if(!right9(R))continue;
  for(const x of ["0","1"])for(let l=0;l<128;l++){
   const L=trim(l.toString(2).padStart(7,"0"));
   const z=track(x,L,R);births+=Number(z.seam&&!L.includes("11"));stops+=Number(z.p.hit);n++;
   if(x==="0"&&L.startsWith("1")&&pairs(L.slice(1))){
    const q=classifier(z.bank);
    if(q!=="escape"&&q!=="QP:01"){
     const y=episode(x,L,R);A(!y.hit&&!y.L.includes("11"),JSON.stringify({x,L,R,bank:z.bank,q,y}));seamSafe++;
    }
   }
  }
 }
 const deaths={},deathRep={};let progress={x:"0",L:"",R:"101"},marker=null,markedBorn=0,maxAge=0,clock=7;
 for(let i=0;i<73000;i++){
  const {p,bank,i:m,added,last,mode,whole,seam}=track(progress.x,progress.L,progress.R);
  const old=marker;A(!p.hit);
  if(!progress.R.startsWith("10110")&&progress.L.startsWith("1")){
   const state=classifier(bank);A(state!=="escape"&&state!=="QP:01");
   stable.set(state,(stable.get(state)??0)+1);
  }
  if(old){
   const pos=bank.length+old.index,depth=pos-m;
   A(progress.R.startsWith("10110"));
   if(depth<0){
    const key=[progress.x,last,mode,m-pos,whole.slice(Math.max(0,pos-4),pos+4)].join("/");
    deaths[key]=(deaths[key]??0)+1;
    deathRep[key]??={i,clock,birthIndex:old.birthIndex,position:old.index,L:progress.L.slice(0,30),R:progress.R.slice(0,40)};
    maxAge=Math.max(maxAge,i-old.born);
    marker=null;
   }else marker={...old,index:depth+added};
  }
  if(seam){
   A(marker===null);
   A(p.R.startsWith("10110"));
   marker={index:bank.length-1-m+added,born:i,birthIndex:bank.length-1-m+added};
   markedBorn++;
  }
  if(marker)A.deepEqual(adjacent(p.L),[marker.index]);else A.deepEqual(adjacent(p.L),[]);
  clock+=p.clock;progress=p;
 }
 const src={x:"0",L:"1010001010110101",R:"101011011101011101011101011101"};
 const y=episode(src.x,src.L,src.R),q=episode(y.x,y.L,y.R);
 A(!y.hit&&q.hit);
 A.equal(y.clock,24);A.equal(q.clock,24);
 const raw=tape(src.x,src.L,src.R);
 for(let i=0;i<48;i++){
  A(transition(raw));
  if(i===23)A.deepEqual(sides(raw),{x:y.x,L:y.L,R:y.R});
 }
 A(raw.q===3&&raw.ones.has(raw.head)&&!transition(raw));
 console.log(JSON.stringify({n,stops,births,seamSafe,blank:{clock,stable:Object.fromEntries(stable),markedBorn,maxAge,marker,deaths,deathRep},
   preparedBorrowed:{src,after:{x:y.x,L:y.L,R:y.R},total:48}}));
}
if(require.main===module)runProbe();
module.exports={track};
