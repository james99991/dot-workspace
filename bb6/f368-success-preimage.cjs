"use strict";
const A=require("node:assert/strict");
const {canon,tagged,product,complement,nfa,determinize,widen,reverseDFA,singleton,directImage}=require("./f368-regular-quotient.cjs");
const {ALPH,advance,finish,init,specialize,minimize,commonWord,accept,encode}=require("./f368-outer-preimage.cjs");
const seed=encode("0","","101"),empty={t:[[0,0,0]],a:[false]};
function padded(d,cap){
 const n=nfa(cap*4),q=n.id();
 d.t.forEach(()=>n.id());
 n.edge(q,"0",q);n.edge(q,"",1);
 const end=n.id();n.a[end]=true;n.edge(end,"0",end);
 d.t.forEach((v,p)=>{
  v.forEach((q,b)=>n.edge(p+1,ALPH[b],q+1));
  if(d.a[p])n.edge(p+1,"",end);
 });
 return minimize(determinize(n,[q],cap));
}
function liveStates(d){
 const p=d.t.map(()=>[]),seen=new Set(d.a.flatMap((a,i)=>a?[i]:[])),todo=[...seen];
 d.t.forEach((v,i)=>v.forEach(j=>p[j].push(i)));
 for(let i=0;i<todo.length;i++)for(const q of p[todo[i]])if(!seen.has(q)){seen.add(q);todo.push(q);}
 return seen;
}
function exactPre(d,domain,cap){
 const qdfa=padded(d,cap),qlive=liveStates(qdfa),inlive=liveStates(domain);
 const n=nfa(cap*4),nodes=[],idx=new Map(),edges=[];
 function intern(st,p,q){
  if(!inlive.has(p)||!qlive.has(q)||st[3]==="H")return null;
  const key=st.join(",")+":"+p+":"+q;
  if(!idx.has(key)){
   const i=n.id();idx.set(key,i);nodes.push([st,p,q]);edges.push([]);
  }
  return idx.get(key);
 }
 function feed(w,q){for(const b of w)q=qdfa.t[q][ALPH.indexOf(b)];return q;}
 let starts=[[init,0]];
 for(let i=0;i<2;i++)starts=starts.flatMap(([st,q])=>advance(st,"0").map(([v,w])=>[v,feed(w,q)]));
 const root=starts.map(([st,q])=>intern(st,0,q)).filter(p=>p!==null);
 for(let i=0;i<nodes.length;i++){
  const [st,p,q]=nodes[i];
  if(domain.a[p]){
   const f=finish(st);
   n.a[i]=!!f&&!f.hit&&qdfa.a[feed(f.out,q)];
  }
  for(let b=0;b<3;b++){
   const j=domain.t[p][b];
   if(!inlive.has(j))continue;
   for(const [u,w] of advance(st,ALPH[b])){
    const e=intern(u,j,feed(w,q));
    if(e!==null){n.t[i][b].push(e);edges[e].push(i);}
   }
  }
 }
 const live=new Set(n.a.flatMap((a,i)=>a?[i]:[])),todo=[...live];
 for(let i=0;i<todo.length;i++)for(const q of edges[todo[i]])if(!live.has(q)){live.add(q);todo.push(q);}
 n.t=n.t.map(es=>es.map(es=>es.filter(q=>live.has(q))));
 return {dfa:minimize(determinize(n,root.filter(q=>live.has(q)),cap)),nodes:nodes.length,live:live.size};
}
function union(a,b){return minimize(product(a,b,(x,y)=>x||y));}
function preciseCheck(d,dom,cap,bad1){
 const old=specialize(padded(d,cap),cap,dom);
 // Old guarded specialize returns dom \ (SuccessPre ∪ Hit).
 const byOld=minimize(product(dom,product(old,bad1,(x,y)=>x||y),(x,y)=>x&&!y));
 const p=exactPre(d,dom,cap).dfa;
 A.equal(commonWord(p,complement(byOld)),null);
 A.equal(commonWord(byOld,complement(p)),null);
}
function audit(){
 const cap=40000,bad1=minimize(specialize(empty,cap)),dom=tagged(cap);
 preciseCheck(singleton(seed),dom,cap,bad1);
 let w=seed;
 for(let k=0;k<8;k++){
  const v=directImage(w);A(v);
  preciseCheck(singleton(v),dom,cap,bad1);
  A(accept(exactPre(singleton(v),dom,cap).dfa,w));
  w=v;
 }
 preciseCheck(minimize(product(dom,bad1,(a,b)=>a&&b)),dom,cap,bad1);
}
function backward(k,cap,rounds,guardDepth=0){
 const dom=tagged(cap),bad1=minimize(specialize(empty,cap));
 const rg=reverseDFA(dom,cap),both=process.env.F368_BOTH==="1";
 let d=minimize(product(dom,bad1,(a,b)=>a&&b));
 let w=seed,protectedOrbit=empty;
 for(let i=0;i<guardDepth;i++){
  A(w!==null);
  protectedOrbit=union(protectedOrbit,singleton(w));w=directImage(w);
 }
 const stats=[];
 for(let i=0;i<=rounds;i++){
  if(accept(d,seed))return {direction:"backward",k,guardDepth,i,stats,seedInAbstractBad:true};
  if(i===rounds)break;
  let pre;
  try {pre=exactPre(d,dom,cap);} catch(e){if(!/ cap$/.test(e.message))throw e;return {direction:"backward",k,guardDepth,i,stats,error:e.message,stage:"preimage"};}
  const {dfa:p,nodes,live}=pre;
  const added=commonWord(p,complement(d));
  stats.push([d.t.length,p.t.length,nodes,live]);
  if(added===null)return {direction:"backward",k,guardDepth,i,stats,closed:true,dfa:d};
  const u=union(d,p);
  if(w===null)throw Error("literal prefix reaches halt");
  // The protected language is not assumed safe for all time: only
  // exclude it if the full pre-widening union is exactly disjoint.
  const protectedConflict=guardDepth?commonWord(u,protectedOrbit):null;
  if(protectedConflict!==null)return {direction:"backward",k,guardDepth,i,stats,protectedConflict};
  try {
  d=widen(u,k,dom,cap);
  if(both){
   const o=reverseDFA(widen(reverseDFA(u,cap),k,rg,cap),cap);
   d=minimize(product(d,o,(a,b)=>a&&b));
  }
  if(guardDepth)d=minimize(product(d,protectedOrbit,(a,b)=>a&&!b));
  } catch(e){if(!/ cap$/.test(e.message))throw e;return {direction:"backward",k,guardDepth,i,stats,error:e.message,stage:"widen"};}
  A.equal(commonWord(u,complement(d)),null);
  A.equal(commonWord(d,complement(dom)),null);
 }
 return {direction:"backward",k,guardDepth,stats,limit:rounds};
}
if(require.main===module){
 audit();
 const cap=Number(process.argv[4]??60000),rounds=Number(process.argv[5]??20);
 for(const guardDepth of (process.argv[3]??"0,5").split(",").map(Number))
  for(const k of (process.argv[2]??"3,5,7").split(",").map(Number)){
   try{console.log(JSON.stringify(backward(k,cap,rounds,guardDepth)));}
   catch(e){if(!/ cap$/.test(e.message))throw e;console.log(JSON.stringify({direction:"backward",k,guardDepth,cap,error:e.message}));}
  }
}
module.exports={exactPre,audit};
