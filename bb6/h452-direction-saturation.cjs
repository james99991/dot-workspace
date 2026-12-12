"use strict";
const A=require("node:assert/strict");
const helper=require("node:fs").existsSync(__dirname+"/f368-regular-quotient.cjs")?".":"../f368-stack";
const {product,complement,nfa,determinize,widen,reverseDFA,singleton}=require(helper+"/f368-regular-quotient.cjs");
const {accept,commonWord}=require(helper+"/f368-outer-preimage.cjs");
const {minimize}=require("./h452-dfa-kernel.cjs");
const {domain,gate,cylinder,pre,move,word}=require("./h452-gate-preimage.cjs");
const code="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA";
const tab=code.replaceAll("_","").match(/.{3}/g);
const ab="01#",modes=[0,1,2,3,4,5],empty={t:[[0,0,0]],a:[false]};
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const diff=(a,b)=>and(a,complement(b));
const emit=(d,q,b)=>d.t[q][ab.indexOf(b)];
const opt=(d,q,w)=>[...w].reduce((z,b)=>emit(d,z,b),q);
const alive=d=>{
 const S=new Set(d.a.map((b,q)=>b?q:null).filter(q=>q!==null)),v=[...S],back=d.t.map(()=>[]);
 for(let p=0;p<d.t.length;p++)for(const q of d.t[p])back[q].push(p);
 for(const q of v)for(const p of back[q])if(!S.has(p)){S.add(p);v.push(p);}
 return S;
};
function dirStar(ds,src,direction,cap,positive=false,endpointOnly=false){
 const N=nfa(cap*4), rows=[], index=new Map(), starts=[];
 const aa=ds.map(alive);
 function id(which,goal,q,state=0,used=0){
  if(!aa[goal].has(q))return null;
  const k=[which,goal,q,state,used].join();
  if(!index.has(k)){index.set(k,N.id());rows.push([which,goal,q,state,used]);}
  return index.get(k);
 }
 function edge(p,word,q){if(q!==null)N.edge(p,word,q);}
 for(const goal of modes){const q=id(0,goal,0);if(q!==null)starts.push(q);}
 for(let i=0;i<rows.length;i++){
  const [phase,goal,q,state,used]=rows[i],d=ds[goal];
  if(phase===0){
   for(const b of "01"){
    edge(i,b,id(0,goal,emit(d,q,b)));
    if(direction==="R"&&(!endpointOnly||tab[goal*2+ +b][1]!=="R"))edge(i,b,id(1,goal,opt(d,q,"#"+b),goal));
   }
   if(direction==="L")edge(i,"#",id(1,goal,q,src));
  }else if(phase===1){
   if(direction==="L"){
    for(const b of "01"){
     const op=tab[state*2+ +b];
     if(state===goal&&(!positive||used)&&(!endpointOnly||op[1]!=="L"))
      edge(i,b,id(3,goal,opt(d,q,"#"+b)));
     if(op[1]==="L")edge(i,b,id(1,goal,emit(d,q,op[0]),op.charCodeAt(2)-65,1));
    }
   }else{
    for(const p of modes)for(const b of "01"){
     const op=tab[2*p+ +b];
     if(op[1]!=="R"||op.charCodeAt(2)-65!==state)continue;
     const q1=emit(d,q,op[0]);
     edge(i,b,id(1,goal,q1,p,1));
     if(p===src)edge(i,"#",id(2,goal,q1,+b));
    }
   }
  }else if(phase===2){
   edge(i,String(state),id(3,goal,q));
  }else{
   N.a[i]=d.a[q];
   for(const b of "01")edge(i,b,id(3,goal,emit(d,q,b)));
  }
 }
 if(direction==="L"){
  // A finite input omits exterior left zeros. Complete only with
  // virtual zero edges after the actual delimiter has been read.
  const pred=N.t.map(()=>[]);
  for(let p=0;p<rows.length;p++)if(rows[p][0]!==0)for(const q of N.t[p][0])pred[q].push(p);
  const F=N.a.flatMap((b,i)=>b?[i]:[]);
  for(let i=0;i<F.length;i++)for(const p of pred[F[i]])if(!N.a[p]){N.a[p]=true;F.push(p);}
 }else{
  // Missing farther right bits precede the written reversed right.
  const seen=new Set(starts);
  for(let i=0;i<starts.length;i++)for(const q of N.t[starts[i]][0])
   if(!seen.has(q)){seen.add(q);starts.push(q);}
 }
 // Remove dead nondeterministic guesses before building subsets.
 const pred=N.t.map(()=>[]);
 for(let p=0;p<N.t.length;p++)for(const es of N.t[p])for(const q of es)pred[q].push(p);
 const S=new Set(N.a.flatMap((x,i)=>x?[i]:[])),todo=[...S];
 for(const p of todo)for(const q of pred[p])if(!S.has(q)){S.add(q);todo.push(q);}
 for(let i=0;i<N.t.length;i++)N.t[i]=N.t[i].map(v=>v.filter(q=>S.has(q)));
 return minimize(determinize(N,starts.filter(q=>S.has(q)),cap));
}
function trim(cfg){
 return {...cfg,L:cfg.L.replace(/0+$/,""),R:cfg.R.replace(/0+$/,"")};
}
function exhaustive(){
 const p=["","0","1","01","10","11","011","101","11011","10000","0110110010","101001111"];
 const target=modes.map(q=>q%2?gate():cylinder([[0,q===0?0:1],[-2,1],[2,0],[4,1]]));
 let checked=0,longest=[0,0];
 for(const direction of ["L","R"])for(const endpoint of [false,true])for(const src of modes){
  const ds=dirStar(target,src,direction,40000,direction==="R"||endpoint,endpoint);
  for(const x of "01")for(const L of p)for(const R of p){
   const z={q:src,x,L,R};let u=z,bad=false,n=0;
   for(;;){
    const op=tab[2*u.q+ +u.x];
    if((n>0||direction==="L"&&!endpoint)&&(!endpoint||op[1]!==direction))bad ||= accept(target[u.q],word(u));
    if(op[1]!==direction)break;
    u=move(u);n++;
    A(n<=Math.max(L.length,R.length)+4);
   }
   A.equal(accept(ds,word(z)),bad,JSON.stringify({direction,endpoint,z,u,bad}));
   A.equal(accept(ds,word({...z,L:L+"000",R:R+"000"})),bad);
   checked++;
   const i=direction==="L"?0:1;longest[i]=Math.max(longest[i],n);
  }
 }
 return {checked,longest};
}
function search({clamp,cap,depth,style,targetName,protect=0,k=0,end=false}){
 const dom=domain(clamp),g=gate(),f0=cylinder([[0,0]]);
 const base=dom.map((u,q)=>targetName==="halt"?(q===5?and(u,f0):empty):
    (q===1||q===4?and(u,g):empty));
 const history=dom.map(()=>[]);
 let z={q:0,x:"0",L:"",R:""};
 for(let t=0;t<protect;t++){history[z.q].push(word(trim(z)));z=move(z);A(z);}
 const known=history.map(xs=>xs.reduce((d,w)=>or(d,singleton(w)),empty));
 const obs=dom.map((g,i)=>product(g,known[i],a=>a));
 const log=[];let d=base;
 for(let i=0;i<depth;i++){
  let step="left";
  try{
   const cutsL=modes.map(q=>dirStar(d,q,"L",cap,end,end));
   step="right";
   const cutsR=modes.map(q=>dirStar(style==="compose"?cutsL.map((t,i)=>or(t,d[i])):d,q,"R",cap,true,end));
   step="join";
   let next=dom.map((g,q)=>and(g,or(d[q],or(cutsL[q],cutsR[q]))));
   let conf=next.map((p,q)=>commonWord(p,known[q]));
   const extra=next.map((p,q)=>commonWord(p,complement(d[q])));
   log.push({i,states:d.map(p=>p.t.length),extra});
   A(!accept(next[0],"#0"),"widened bad language hit blank, not a literal witness");
   if(conf.some(w=>w!==null))return {i,conf,log};
   if(extra.every(w=>w===null))return {i,closed:true,log,dfa:d};
   if(k){
    step="widen";
    next=next.map((p,q)=>widen(p,k,obs[q],cap));
    conf=next.map((p,q)=>commonWord(p,known[q]));
    A(conf.every(w=>w===null),JSON.stringify({conf}));
   }
   d=next;
  }catch(e){if(!/cap/.test(e.message))throw e;return {i,step,error:e.message,log};}
 }
 return {depth,closed:false,log};
}
const blankWords={t:[[0,3,1],[2,3,3],[2,3,3],[3,3,3]],a:[false,false,true,false]};
function turnDomain(clamp){
 const old=domain(clamp), table=["L","R"].map(direction=>{
  const before=direction==="L"?"R":"L";
  return modes.map(q=>{
   let x=empty;
   for(const b of "01"){
    if(tab[2*q+ +b][1]!==direction)continue;
    for(const op of tab){
     if(op[1]!==before||op.charCodeAt(2)-65!==q)continue;
     // Previous write is on the other side of head from its move.
     x=or(x,cylinder([[0,+b],[before==="R"?-1:1,+op[0]]]));
    }
   }
   if(direction==="R"&&q===0)x=or(x,blankWords);
   return and(old[q],x);
  });
 });
 return table;
}
function turnAudit(N=2500){
 const dom=turnDomain(false);
 let z={q:0,x:"0",L:"",R:""},prev="L",turns=0;
 for(let i=0;i<N;i++){
  const op=tab[2*z.q+ +z.x];A.notEqual(op,"---");
  if(op[1]!==prev){A(accept(dom[op[1]==="L"?0:1][z.q],word(z)));turns++;}
  prev=op[1];z=move(z);
 }
 return {steps:N,turns};
}
function turnSearch({clamp=false,cap,depth,ordered=true,k=0,protect=0}){
 const dom=turnDomain(clamp),stop=modes.map(q=>q===5?cylinder([[0,0],[1,0]]):empty);
 let L=modes.map(()=>empty),R=modes.map(()=>empty);
 const visits=[modes.map(()=>[]),modes.map(()=>[])];
 let z={q:0,x:"0",L:"",R:""},prev="L";
 for(let i=0;i<protect;i++){
  const op=tab[2*z.q+ +z.x];A.notEqual(op,"---");
  if(op[1]!==prev)visits[op[1]==="L"?0:1][z.q].push(word(trim(z)));
  prev=op[1];z=move(z);
 }
 const protectedD=visits.map(t=>t.map(xs=>xs.reduce((d,w)=>or(d,singleton(w)),empty)));
 const obs=dom.map((a,i)=>a.map((d,q)=>product(d,protectedD[i][q],a=>a)));
 const log=[];
 for(let i=0;i<depth;i++){
  let step="left";
  try{
   const a=modes.map(q=>and(dom[0][q],or(L[q],dirStar(modes.map(v=>or(R[v],stop[v])),q,"L",cap,true,true))));
   step="right";
   const b=modes.map(q=>and(dom[1][q],or(R[q],dirStar(ordered?a:L,q,"R",cap,true,true))));
   const extra=[a.map((t,q)=>commonWord(t,complement(L[q]))),b.map((t,q)=>commonWord(t,complement(R[q])))];
   log.push({i,states:[a.map(t=>t.t.length),b.map(t=>t.t.length)],extra});
   A(!accept(b[0],"#0"),"widened bad language hit blank, not a literal witness");
   const conflicts=[a,b].map((xs,i)=>xs.map((d,q)=>commonWord(d,protectedD[i][q])));
   if(conflicts.some(xs=>xs.some(x=>x!==null)))return {i,conflicts,log};
   if(extra.every(xs=>xs.every(x=>x===null)))return {i,closed:true,log,dfa:[a,b]};
   if(k){step="widen";L=a.map((t,q)=>widen(t,k,obs[0][q],cap));R=b.map((t,q)=>widen(t,k,obs[1][q],cap));}
   else {L=a;R=b;}
  }catch(e){if(!/cap/.test(e.message))throw e;return {i,step,error:e.message,log};}
 }
 return {depth,closed:false,log};
}
if(require.main===module){
 console.log(JSON.stringify({directionAudit:exhaustive()}));
 const cap=Number(process.argv[2]??60000),depth=Number(process.argv[3]??18);
 for(const [clamp,style,targetName,k,protect] of [[false,"union","halt",0,0],[true,"union","halt",0,0],[true,"compose","halt",0,0],
 [true,"union","gate",0,0],[true,"compose","gate",0,0],[true,"union","halt",4,300],[true,"union","halt",6,300],[true,"compose","halt",6,300]]){
  try{const x=search({clamp,cap,depth,style,targetName,k,protect});console.log(JSON.stringify({clamp,style,targetName,k,protect,...x}));}
  catch(e){if(!/widened bad language/.test(e.message))throw e;console.log(JSON.stringify({clamp,style,targetName,k,protect,error:e.message}));}
 }
}
module.exports={dirStar,exhaustive,search,turnDomain,turnAudit,turnSearch,code};
