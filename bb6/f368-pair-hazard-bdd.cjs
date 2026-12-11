"use strict";
// Exact ROBDD saturation of finite-depth backward reachability on
// relative tape coordinates. Support is not truncated. A size limit
// stops the experiment without drawing a reachability conclusion.
const A=require("node:assert/strict");
const table="1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD".replaceAll("_","").match(/.{3}/g)
 .map(w=>w==="---"?null:{q:w.charCodeAt(2)-65,w:Number(w[0]),d:w[1]==="R"?1:-1});
const {transition}=require("./f368-replay.cjs");
class Arena{
 constructor(){this.V=[Infinity,Infinity];this.L=[0,1];this.H=[0,1];this.unique=new Map();this.cache=new Map();}
 mk(v,l,h){
  if(l===h)return l;
  const k=v+","+l+","+h,exists=this.unique.get(k);
  if(exists!==undefined)return exists;
  const n=this.V.length;this.V.push(v);this.L.push(l);this.H.push(h);this.unique.set(k,n);
  return n;
 }
 or(x,y){
  if(x===0||x===y)return y;if(y===0)return x;
  if(x===1||y===1)return 1;
  if(x>y)[x,y]=[y,x];
  const k=x+","+y,old=this.cache.get(k);if(old!==undefined)return old;
  const vx=this.V[x],vy=this.V[y],v=Math.min(vx,vy);
  const a=v===vx?this.L[x]:x,b=v===vy?this.L[y]:y;
  const c=v===vx?this.H[x]:x,d=v===vy?this.H[y]:y;
  const n=this.mk(v,this.or(a,b),this.or(c,d));this.cache.set(k,n);return n;
 }
 // Pull a destination window backward through a definite transition:
 // force the written cell, and express all remaining coordinates
 // relative to the old head rather than the new head.
 take(root,delta,write){
  const mem=new Map(),w=-delta;
  const go=x=>{
   if(x<2)return x;
   const hit=mem.get(x);if(hit!==undefined)return hit;
   const v=this.V[x],n=v===w?go(write?this.H[x]:this.L[x]):
      this.mk(v+delta,go(this.L[x]),go(this.H[x]));
   mem.set(x,n);return n;
  };
  return go(root);
 }
 withHead(root,s){
  const mem=new Map(),go=x=>{
   if(x<2||this.V[x]>0)return s?this.mk(0,0,x):this.mk(0,x,0);
   if(this.V[x]===0)return s?this.mk(0,0,this.H[x]):this.mk(0,this.L[x],0);
   const hit=mem.get(x);if(hit!==undefined)return hit;
   const n=this.mk(this.V[x],go(this.L[x]),go(this.H[x]));mem.set(x,n);return n;
  };
  return go(root);
 }
 compact(R){
  const a=new Arena(),mem=new Map(),go=x=>{
   if(x<2)return x;
   const h=mem.get(x);if(h!==undefined)return h;
   const n=a.mk(this.V[x],go(this.L[x]),go(this.H[x]));mem.set(x,n);return n;
  };
  return {a,roots:R.map(go)};
 }
 eval(root,bit){let n=root;while(n>=2)n=bit(this.V[n])?this.H[n]:this.L[n];return !!n;}
}
function start(targets){
 const a=new Arena(),roots=Array(6).fill(0);
 for(const {q,b,lo} of targets){
  let x=1;
  for(let i=b.length-1;i>=0;i--){
   if(b[i]==="0")x=a.mk(lo+i,x,0);
   if(b[i]==="1")x=a.mk(lo+i,0,x);
  }
  roots[q]=a.or(roots[q],x);
 }
 a.cache.clear();
 return {a,roots};
}
function extend(cur,atMost=true){
 const {a,roots}=cur,next=atMost?[...roots]:Array(6).fill(0);
 for(let i=0;i<12;i++){
  const t=table[i];
  if(t===null)continue;
  const p=i>>1,s=i&1,g=a.take(roots[t.q],t.d,t.w);
  next[p]=a.or(next[p],a.withHead(g,s));
 }
 if(next.every((v,i)=>v===roots[i]))return {...cur,closed:true};
 return {...a.compact(next),closed:false};
}
function check(targets){
 const is=(s,t)=>s.q===t.q&&[...t.b].every((v,i)=>v==="?"||Number(v)===Number(s.ones.has(s.head+t.lo+i)));
 let cur=start(targets),seed=0x9e3779b9,checked=0;
 const r=()=>{seed=(Math.imul(seed,1664525)+1013904223)|0;return seed>>>8;};
 for(let k=0;k<=14;k++){
  for(let i=0;i<1500;i++){
   const src={q:r()%6,head:0,ones:new Set(),ticks:0};
   for(let j=-18;j<=18;j++)if(r()&1)src.ones.add(j);
   const prediction=cur.a.eval(cur.roots[src.q],j=>src.ones.has(j));
   let ok=false;
   for(let j=0;j<=k;j++){
    if(targets.some(t=>is(src,t))){ok=true;break;}
    if(!transition(src))break;
   }
   A.equal(prediction,ok);checked++;
  }
  cur=extend(cur);
 }
 return checked;
}
function saturation(name,targets,{cap=220000,depth=200}={}){
 let cur=start(targets),history=[];
 for(let n=0;n<=depth;n++){
  const size=cur.a.V.length-2;
  history.push(size);
  const hit=cur.a.eval(cur.roots[0],()=>false);
  if(hit||cur.closed||size>cap||n===depth)
   return {name,depth:n,hitBlank:hit,closed:!!cur.closed,live:size,history:history.filter((_,i)=>i%5===0||i===n)};
  cur=extend(cur);
 }
}
if(require.main===module){
 const tAL=[{q:0,lo:-3,b:"01101"}];
 const tD=[{q:3,lo:0,b:"1"}];
 const target=[...tAL,...tD];
 const T=start([{q:2,lo:-4,b:"11000"},{q:5,lo:-4,b:"11001"}]);
 let C=start(tD);for(let n=0;n<4;n++)C=extend(C,false);
 const signature=(a,u)=>u<2?String(u):a.V[u]+":"+signature(a,a.L[u])+":"+signature(a,a.H[u]);
 A.deepEqual(C.roots.map(u=>signature(C.a,u)),T.roots.map(u=>signature(T.a,u)));
 console.log(JSON.stringify({crossChecked:check(target),rawD1ExactFourStepPreimage:true}));
 const cap=Number(process.argv[2]??220000);
 for(const [name,T] of [["AL odd-zero",tAL],["raw D1",tD]]){
  const r=saturation(name,T,{cap});
  console.log(JSON.stringify(r));
 }
}
module.exports={start,extend,saturation};
