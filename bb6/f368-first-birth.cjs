"use strict";
const A=require("node:assert/strict");
const {ALPH,init,advance,accept,encode,decoder,commonWord,minimize}=require("./f368-outer-preimage.cjs");
const {qualifiedTagged,nfa,determinize,product,complement,image,widen,reverseDFA,singleton}=require("./f368-regular-quotient.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const {auditOne}=require("./f368-first-exit-audit.cjs");
const {transition}=require("./f368-replay.cjs");
const {tape}=require("./f368-two-sweep.cjs");
const clean={t:[[0,0,1],[2,2,4],[2,3,4],[2,4,4],[4,4,4]],a:[false,false,true,true,false]};
const empty={t:[[0,0,0]],a:[false]};
const intersect=(a,b)=>minimize(product(a,b,(x,y)=>x&&y));
const union=(a,b)=>minimize(product(a,b,(x,y)=>x||y));
const seed=encode("0","","101");
function birthDfa(cap){
 const n=nfa(cap),states=[],index=new Map();
 function id(st){
  const k=JSON.stringify(st);
  if(!index.has(k)){index.set(k,n.id());states.push(st);}
  return index.get(k);
 }
 function edge(st,b){
  if(st[0]==="B")return b==="#"?[]:[st];
  if(st[0]==="L"){
   if(b!=="1")return [];
   if(st[4])return [["B"]];
   return advance(st.slice(0,4),b).some(([t])=>t[3]==="H")?[["B"]]:[];
  }
  if(st[0]==="M"){
   if(b!=="0")return [];
   const [q]=advance(st,b);
   return [[...q[0],st[3]==="C"]];
  }
  return advance(st,b).map(([v])=>v);
 }
 const starts=edge(init,"0").flatMap(st=>edge(st,"0"));
 const roots=starts.map(id);
 for(let i=0;i<states.length;i++){
  const t=states[i];
  n.a[i]=t[0]==="B";
  for(const b of ALPH) for(const q of edge(t,b))n.edge(i,b,id(q));
 }
 return minimize(determinize(n,roots,cap));
}
function factory(cap){
 const qualified=qualifiedTagged(cap),dom=intersect(qualified,clean);
 const hazard=intersect(dom,birthDfa(cap));
 return {dom,hazard};
}
function audit(f){
 let n=0,fresh=0,stops=0,freshPrepared;
 for(let r=1;r<8192;r++){
  const R=r.toString(2).replace(/0+$/,"");
  for(const x of ["0","1"])for(const L of ["","1","10101","000001","0101000101","1000101","111"]){
   const w=encode(x,L,R);if(!accept(f.dom,w))continue;
   const u=decoder(w),q=auditOne(u,false),pred=accept(f.hazard,w);
   A.equal(pred,q.p.hit||q.fresh.length>0,JSON.stringify({u,q,pred}));
   if(pred){
    const c=tape(u.x,u.L,u.R);
    for(let i=0;i<q.p.clock;i++)A(transition(c));
    if(q.p.hit){A(c.q===3&&c.ones.has(c.head)&&!transition(c));stops++;}
    else{A(c.q===0);fresh++;freshPrepared??={u,clock:q.p.clock,fresh:q.fresh};}
   }
   n++;
  }
 }
 return {n,fresh,stops,freshPrepared};
}
function backward(f,cap,depth){
 let d=f.hazard,total=empty;
 const rows=[];
 for(let i=0;i<depth;i++){
  const extra=commonWord(d,complement(total));
  if(extra===null){
   const p=exactPre(total,f.dom,cap);
   A.equal(commonWord(p.dfa,complement(total)),null);
   return {closed:true,depth:i,rows,blocked:total.t.length};
  }
  if(accept(d,seed))return {seedInExactLayer:i,rows};
  total=union(d,total);
  let p;
  try {p=exactPre(d,f.dom,cap);}
  catch(e){if(!/ cap$/.test(e.message))throw e;return {error:e.message,i,rows,states:d.t.length};}
  rows.push([d.t.length,p.nodes,p.live,extra]);
  d=p.dfa;
 }
 return {depth,rows,unclosed:true};
}
function forward(f,k,cap,depth,both=true,horizons=0){
 let d=singleton(seed), rg=both?reverseDFA(f.dom,cap):null,guard=f.dom;
 let alert=f.hazard, layer=f.hazard;
 for(let h=1;h<horizons;h++){layer=exactPre(layer,f.dom,cap).dfa;alert=union(alert,layer);}
 if(horizons){
  guard=product(f.dom,alert,(a,b)=>a&&!b);
  if(both)rg=product(rg,reverseDFA(alert,cap),(a,b)=>a&&!b);
 }
 const rows=[],history=[],unions=[];
 for(let i=0;i<depth;i++){
  history.push(d);
  const a=commonWord(d,f.hazard);
  if(a!==null){
   const u=decoder(a),q=auditOne(u,true);
   A(q.p.hit||q.fresh.length>0);
   let w=a;const lineage=[];
   for(let j=i;j>0;j--){
    if(!accept(unions[j-1],w)){lineage.push({inventedAt:j,word:w,input:decoder(w)});break;}
    if(accept(history[j-1],w))continue;
    const prev=commonWord(history[j-1],exactPre(singleton(w),f.dom,cap).dfa);
    A(prev!==null);lineage.push({step:j,from:prev,to:w});w=prev;
   }
   return {k,both,horizons,i,rows,prepared:{u,clock:q.p.clock,hit:q.p.hit,fresh:q.fresh},lineage};
  }
  let stage="image";
  try{
   const post=image(d,cap);
   A.equal(commonWord(post,complement(f.dom)),null);
   const v=union(d,post);
   rows.push([d.t.length,post.t.length,v.t.length]);
   if(commonWord(post,complement(d))===null)return {k,both,horizons,i,rows,closed:true,dfa:d};
   unions.push(v);stage="widen";
   d=widen(v,k,guard,cap);
   if(both)d=intersect(d,reverseDFA(widen(reverseDFA(v,cap),k,rg,cap),cap));
   A.equal(commonWord(v,complement(d)),null);
   A.equal(commonWord(d,complement(f.dom)),null);
  }catch(e){if(!/ cap$/.test(e.message))throw e;return {k,both,horizons,i,stage,rows,error:e.message};}
 }
 return {k,both,horizons,depth,rows,closed:false};
}
if(require.main===module){
 const cap=Number(process.argv[2]??60000),depth=Number(process.argv[3]??18);
 const f=factory(cap);
 console.log(JSON.stringify({audit:audit(f),domain:f.dom.t.length,target:f.hazard.t.length}));
 if(process.argv[4]==="post"){
  const dirs=process.env.F368_ONE_SIDE!=="1";
  for(const k of (process.argv[6]??"6,8,12,16,24,32").split(",").map(Number)){
   try{console.log(JSON.stringify(forward(f,k,cap,depth,dirs,Number(process.argv[5]??0))));}
   catch(e){if(!/ cap$/.test(e.message))throw e;console.log(JSON.stringify({k,stage:"guard",error:e.message}));}
  }
 }else console.log(JSON.stringify(backward(f,cap,depth)));
}
module.exports={factory,audit,backward,forward};
