"use strict";
const A=require("node:assert/strict");
const {advance,finish,init,ALPH,encode,decoder,run,right9,specialize,commonWord,accept,closureWitness}=require("./f368-outer-preimage.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const {transition}=require("./f368-replay.cjs");
const {tape}=require("./f368-two-sweep.cjs");
function singleton(z){
 const w=encode(z.x,z.L,z.R),last=w.length,sink=last+1;
 const t=Array.from({length:sink+1},(_,i)=>ALPH.map(b=>
  i===0&&b==="0"?0:i===last&&b==="0"?last:i<last&&w[i]===b?i+1:sink));
 return {t,a:t.map((_,i)=>i===last)};
}
function lineage(bad,history){
 const chain=[];
 for(let i=history.length-2;i>=0;i--){
  const z=decoder(bad),pre=specialize(singleton(z),100000),w=commonWord(history[i],pre);
  if(w===null){chain.push({round:i+1,invented:z});return chain;}
  const got=run(w);
  A(got!==null);A.deepEqual(decoder(got),z);
  chain.push({round:i,realPredecessor:decoder(w),word:w});
  bad=w;
 }
 return chain;
}
const EDGE=[[1,2],[1,1],[3,1],[1,4],[3,5],[3,6],[7,1],[1,8],[3,6]];
const seed="101#0";
const rightStart=-1;
function sideStep(s,b){
 if(s===-2)return -2;
 if(s===-3)return b==="#"?-2:-3;
 if(s===-4)return b==="#"?-2:-3;
 if(b==="#")return (s&1)>0?-4:-2;
 if(s===rightStart){if(b==="0")return s;s=(1<<4)|(1<<8);}
 let t=0;
 for(let a=0;a<9;a++)if((s>>EDGE[a][Number(b)])&1)t|=1<<a;
 return t||-2;
}
const PAIR=[[4,2,3,0,4],[1,3,2,0,4]];
function obsAdvance(p,b){
 const got=[];
 for(const a of p.split(";")){
  if(a==="O"){got.push(a);if(b==="0")got.push("V000");}
  else{
   const n=+a[1],v=+a[2],q=+a[3];
   if(a[0]==="V")got.push("S"+Math.min(n+1,2)+b+(n===0?q:PAIR[1-Number(b)][q]));
   else if(b==="1")got.push("V"+n+v+q);
  }
 }
 return [...new Set(got)].sort().join(";");
}
const obsStart=obsAdvance(obsAdvance("O","0"),"0");
const usesObs=mode=>typeof mode==="string";
function pStart(mode){return usesObs(mode)?"R"+obsStart:"R";}
function markerClass(s,mode){
 const n=usesObs(mode)?Number(mode.slice(1)):mode;
 return typeof n==="number"&&n>0?s.slice(-n).replace(/\^/g,"0"):"";
}
function label(p,b,mode){
 if(!mode)return "";
 if(b==="#")return "M:";
 if(usesObs(mode)&&p[0]==="R")return "R:";
 return p+":";
}
function nextPhase(s,p,b,mode){
 if(b==="#"){
  const cl=markerClass(s,mode);
  if(!usesObs(mode))return "H"+cl;
  const st=p.slice(1).split(";").filter(w=>w.startsWith("V20"));
  A(st.length<=1);
  return "H"+(st[0]?.[3]??"X")+cl;
 }
 if(p[0]==="H"){
  if(!usesObs(mode))return "L"+p.slice(1);
  return "L"+(p[1]==="X"?"X":PAIR[1-Number(b)][+p[1]])+p.slice(2);
 }
 if(usesObs(mode)&&p[0]==="R")return "R"+obsAdvance(p.slice(1),b);
 return p;
}
function makeDFA(k,set,pad,partitioned){
 const states=[],idx=new Map(),t=[],a=[];
 function id(s,g,p){
  if(g===-2){s="";p="";}
  const z=g+":"+s+":"+p;
  if(!idx.has(z)){idx.set(z,states.length);states.push([s,g,p]);}
  return idx.get(z);
 }
 id("^".repeat(k-1),rightStart,pStart(partitioned));
 for(let i=0;i<states.length;i++){
  const [s,g,p]=states[i];
  let e=s,ok=(g===-3);
  if(ok)for(let j=0;j<k-1;j++){
   if(!set.has(label(p,"$",partitioned)+(e+"$")))ok=false;
   e=(e+"$").slice(1);
  }
  a.push(ok);
  t.push(ALPH.map(b=>{
   if(g===-2||!set.has(label(p,b,partitioned)+s+b))return id("",-2,"");
   return id((s+b).slice(1),sideStep(g,b),nextPhase(s,p,b,partitioned));
  }));
 }
 return {t,a,states};
}
function addWord(word,k,partitioned,bag){
 let s="^".repeat(k-1),p=pStart(partitioned);
 for(const b of word+"$".repeat(k-1)){
  bag.add(label(p,b,partitioned)+s+b);
  p=nextPhase(s,p,b,partitioned);
  s=(s+b).slice(1);
 }
}
// Exact post-image k-gram collection. A discovered edge only
// contributes when a valid complete input extends it. Reverse liveness
// discards dead delimiter guesses and disallowed input words.
function post(k,dfa,pad,partitioned,stateCap){
 const nodes=[],index=new Map(),pred=[],walk=[];
 function id(t,q,s,d,par,letter,emitted){
  const key=t.join(",")+":"+q+":"+s+":"+d;
  if(!index.has(key)){
   if(nodes.length>=stateCap)throw new Error("post state cap");
   index.set(key,nodes.length);nodes.push({t,q,s,d,par,letter});pred.push([]);
  }
  const i=index.get(key);
  if(par!==-1)pred[i].push([par,emitted,letter]);
  return i;
 }
 function output(s,p,word){
  const gs=[];
  for(const b of word){
   gs.push(label(p,b,partitioned)+s+b);
   p=nextPhase(s,p,b,partitioned);
   s=(s+b).slice(1);
  }
  return {s,p,gs};
 }
 const first=output("^".repeat(k-1),pStart(partitioned),"0".repeat(pad));
 let internal=[[init,""]];
 for(let i=0;i<2;i++)internal=internal.flatMap(([st,s])=>advance(st,"0").map(([v,w])=>[v,s+w]));
 const boot=[];
 for(const [t,o] of internal){
  const z=output(first.s,first.p,o);
  boot.push([id(t,0,z.s,z.p,-1,"",[]),[...first.gs,...z.gs]]);
 }
 const good=[],accepting=[],inverse=new Set();
 let bad=null;
 function trace(i){let w="";while(nodes[i].par!==-1){w=nodes[i].letter+w;i=nodes[i].par;}return w;}
 for(let i=0;i<nodes.length;i++){
  const u=nodes[i];
  if(dfa.a[u.q]){
   const f=finish(u.t);
   if(f){
    if(f.hit){if(bad===null)bad=trace(i);}
    else{
     const z=output(u.s,u.d,f.out+"0".repeat(pad)+"$".repeat(k-1));
     good.push(i);accepting.push(z.gs);
    }
   }
  }
  for(let j=0;j<3;j++){
   const q=dfa.t[u.q][j],b=ALPH[j];
   if(dfa.states[q][1]===-2)continue;
   for(const [t,w] of advance(u.t,b)){
    const z=output(u.s,u.d,w);
    id(t,q,z.s,z.p,i,b,z.gs);
   }
  }
 }
 const traceOn=process.env.F368_TRACE==="1", proof=new Map(), tail=new Map();
 function record(g,edge){inverse.add(g);if(traceOn&&!proof.has(g))proof.set(g,edge);}
 for(let j=0;j<accepting.length;j++){
  const i=good[j];
  if(traceOn)tail.set(i,null);
  for(const g of accepting[j])record(g,[i,-1,""]);
 }
 let live=new Set(good);
 for(let j=0;j<good.length;j++){
  const i=good[j];
  for(const [p,gs,b] of pred[i]){
   for(const g of gs)record(g,[p,i,b]);
   if(!live.has(p)){
    good.push(p);live.add(p);
    if(traceOn)tail.set(p,[i,b]);
   }
  }
 }
 for(const [i,gs] of boot)if(live.has(i))for(const g of gs)record(g,[-1,i,""]);
 function source(g){
  const [p,i,b]=proof.get(g);
  let w=(p===-1?"":trace(p))+b;
  if(i!==-1)for(let q=i;tail.get(q)!==null;){
   const [next,b]=tail.get(q);w+=b;q=next;
  }
  const v=run(w);
  A(v!==null);
  return {input:decoder(w),output:decoder(v)};
 }
 return {nodes:nodes.length,live:live.size,grams:inverse,bad,source};
}
function search(k,partitioned,stateCap,limit=80){
 const pad=k,zero="0".repeat(pad);
 const grams=new Set();
 addWord(zero+seed+zero,k,partitioned,grams);
 let old=null,lastPost=null,lastAdded=new Set();
 const history=[];
 for(let i=0;i<limit;i++){
  const d=makeDFA(k,grams,pad,partitioned);
  A(accept(d,zero+seed+zero));
  history.push(d);
  let p;
  try {p=post(k,d,pad,partitioned,stateCap);}
  catch(e){if(e.message!=="post state cap")throw e;console.log(JSON.stringify({k,partitioned,i,cap:stateCap,capped:true}));return;}
  if(p.bad!==null){
   const input=decoder(p.bad),h=episode(input.x,input.L,input.R);
   A(right9(input.R));A(h.hit);A.equal(run(p.bad),null);
   const c=tape(input.x,input.L,input.R);
   for(let j=0;j<h.clock;j++)A(transition(c));
   A(c.q===3&&c.ones.has(c.head)&&!transition(c));
   console.log(JSON.stringify({k,partitioned,i,grams:grams.size,dfa:d.t.length,nodes:p.nodes,live:p.live,
    bad:{...input,clock:h.clock,word:p.bad,admittedPreviously:old===null?null:accept(old,p.bad)},
    lineage:process.env.F368_TRACE==="1"?lineage(p.bad,history):undefined,
    borrowed:process.env.F368_TRACE==="1"&&lastPost?(()=>{const qs=new Set();addWord(p.bad,k,partitioned,qs);
     return [...qs].filter(g=>lastAdded.has(g)).slice(0,8).map(g=>({g,...lastPost.source(g)}));
    })():undefined}));
   return;
  }
  const n=grams.size;
  lastAdded=new Set([...p.grams].filter(g=>!grams.has(g)));
  for(const g of lastAdded)grams.add(g);
  if(n===grams.size){
   // The direct closure oracle checks on unpadded outputs, which can
   // use different representations. Do not equate this with failure
   // of the deliberately padded post-image certificate.
   console.log(JSON.stringify({k,partitioned,i,grams:n,dfa:d.t.length,nodes:p.nodes,closedInModel:true,set:[...grams]}));
   return;
  }
  old=d;
  if(process.env.F368_TRACE==="1")lastPost=p;
 }
 console.log(JSON.stringify({k,partitioned,limit,grams:grams.size}));
}
if(require.main===module){
 for(let k=Number(process.argv[2]??3);k<=Number(process.argv[3]??12);k++)
  for(const p of process.argv[5]==="observed"?["o0","o"+(k-1)]:process.argv[5]==="linked"?[Math.min(3,k-1),Math.min(6,k-1),k-1]:[false,true])
   search(k,p,Number(process.argv[4]??350000));
}
