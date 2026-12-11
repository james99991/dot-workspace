"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sweep}=require("./f368-two-sweep.cjs");
const thin="10110";
const start=m=>m+":";
const hit="hit",escape="escape";
// DFA over *old* left bits. At any return to the thin entrance feed
// the newly created virtual bits immediately, never reread old bits.
function next(s,b){
 if(s===hit||s===escape)return s;
 const [m,old]=s.split(":");
 const p=old+b;
 if(p==="11")return m==="QQ"?"P:00":escape;
 if(p.length<3)return m+":"+p;
 if(p==="011")return hit;
 if(p==="010")return start("P");
 if(p.startsWith("10"))return start(m==="P"?"QP":"QQ");
 A(p.startsWith("00"));
 return m==="P"?"P:"+(p[2]==="0"?"1":"0"):escape;
}
const init=x=>"P:"+(x==="1"?"0":"1");
function read(x,L){
 let s=init(x),i=0;
 while(s!==hit&&s!==escape) {
  A(i<=L.length+9,"zero tail should resolve");
  s=next(s,L[i++]??"0");
 }
 return {s,i};
}
function minimize(){
 let labels=[init("0"),init("1")];
 for(let i=0;i<labels.length;i++)for(const b of ["0","1"]){
  const n=next(labels[i],b);if(!labels.includes(n))labels.push(n);
 }
 let v=labels.map(s=>s===hit?2:s===escape?1:0);
 for(;;){
  const bags=[];
  const w=labels.map((s,i)=>{
   const key=[v[i],...["0","1"].map(b=>v[labels.indexOf(next(s,b))])].join();
   if(!bags.includes(key))bags.push(key);return bags.indexOf(key);
  });
  if(w.every((x,i)=>x===v[i]))break; v=w;
 }
 return {number:labels.length,initial:[v[0],v[1]],rows:[...new Set(v)].map(i=>{
  const ss=labels.filter((s,j)=>v[j]===i);
  return [i,ss,...["0","1"].map(b=>v[labels.indexOf(next(ss[0],b))])];
 })};
}
const Labeled=({x,L,R,clock})=>({x,L,R,clock});
function audit(){
 let n=0,hits=0,maxReturns=0,maxReadBeyond=0;
 for(const x of ["0","1"])for(let l=0;l<2048;l++)for(const T of ["","1","011","10101","111101101"]){
  const L=l.toString(2).padStart(11,"0");
  let u={x,L,R:thin+T},p,clock=0,count=0;
  do{
   A(count++<L.length+8);
   p=sweep(u.x,u.L,u.R);clock+=p.clock;u=p;
  }while(!p.hit&&u.R.startsWith(thin));
  const result=read(x,L);
  A.equal(result.s,p.hit?hit:escape);
  maxReadBeyond=Math.max(maxReadBeyond,result.i-L.length);
  const c=tape(x,L,thin+T);
  for(let i=0;i<clock;i++)A(transition(c));
  if(p.hit)A(c.q===3&&c.ones.has(c.head)&&!transition(c));
  else A.equal(c.q,0);
  n++;hits+=Number(p.hit);maxReturns=Math.max(maxReturns,count);
 }
 let u={x:"0",L:"",R:"101"},episodes=0,events=0,phase=false;
 for(let i=0;i<73000;i++){
  if(u.R.startsWith(thin)){
   if(!phase){A.equal(read(u.x,u.L).s,escape);episodes++;}
   phase=true;events++;
  }else phase=false;
  u=sweep(u.x,u.L,u.R);A(!u.hit);
 }
 const wide={x:"0",L:"1",R:"101010101111101"};
 const w=sweep(wide.x,wide.L,wide.R);
 A.deepEqual([w.x,w.L,w.R,w.clock,w.hit],["0","01010101011","101101",26,false]);
 A.equal(read(w.x,w.L).s,hit);
 const stop=sweep(w.x,w.L,w.R);
 A(stop.hit); A.equal(w.clock+stop.clock,51);
 const raw=tape(wide.x,wide.L,wide.R);
 for(let j=0;j<51;j++)A(transition(raw));
 A(raw.q===3&&raw.ones.has(raw.head)&&!transition(raw));
 console.log(JSON.stringify({n,hits,maxReturns,maxReadBeyond,blankPrefix:{episodes,events},
  widePreparedWitness:{...wide,thin:Labeled(w),stop:51},dfa:minimize()}));
}
if(require.main===module)audit();
module.exports={read,next,init,minimize};
