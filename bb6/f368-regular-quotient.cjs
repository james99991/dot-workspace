"use strict";
const A=require("node:assert/strict");
const {ALPH,advance,finish,init,encode,decoder,run,specialize,minimize,accept,commonWord,right9}=require("./f368-outer-preimage.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const {transition}=require("./f368-replay.cjs");
const {tape}=require("./f368-two-sweep.cjs");
const seed=encode("0","","101");
// Finite canonical tape words: reverse right, "#", head bit, left.
// The untrimmed left has arbitrary zeros after the final 1.
const shape={
 t:[[5,1,5],[1,1,2],[3,3,5],[4,3,5],[4,3,5],[5,5,5]],
 a:[false,false,false,true,false,false]
};
const RIGHT9=[[1,2],[1,1],[3,1],[1,4],[3,5],[3,6],[7,1],[1,8],[3,6]];
function world(right9=true){
 const states=[],idx=new Map(),t=[],a=[];
 function id(q,m){
  if(q===5)m=0;
  const k=q+":"+m;
  if(!idx.has(k)){idx.set(k,states.length);states.push([q,m]);}
  return idx.get(k);
 }
 id(0,right9?(1<<4)|(1<<8):0);
 for(let i=0;i<states.length;i++){
  const [q,m]=states[i];a.push(shape.a[q]);
  t.push(ALPH.map((_,b)=>{
   const u=shape.t[q][b]; let n=m;
   if(q<2&&b<2){
    if(right9){
     n=0;
     for(let j=0;j<9;j++)if((m>>RIGHT9[j][b])&1)n|=1<<j;
    }else n=((m<<1)|b)&7;
   }
   if(q===1&&b===2&&!(right9?(m&1):m===5))return id(5,0);
   return id(u,n);
  }));
 }
 return minimize({t,a});
}
const canon=world();
const prefix101=world(false);
const complement=d=>({t:d.t,a:d.a.map(x=>!x)});
const empty={t:[[0,0,0]],a:[false]};
function product(d,e,f){
 const states=[],idx=new Map(),t=[],a=[];
 function id(p,q){
  const k=p+":"+q;
  if(!idx.has(k)){
   if(states.length>=300000)throw Error("product cap");
   idx.set(k,states.length);states.push([p,q]);
  }
  return idx.get(k);
 }
 id(0,0);
 for(let i=0;i<states.length;i++){
  const [p,q]=states[i];
  a.push(f(d.a[p],e.a[q]));
  t.push(ALPH.map((_,b)=>id(d.t[p][b],e.t[q][b])));
 }
 return {t,a,states};
}
function nfa(cap){
 const t=[],a=[];
 function id(){if(t.length>=cap)throw Error("NFA cap");t.push([[],[],[],[]]);a.push(false);return t.length-1;}
 function edge(p,word,q){
  if(!word){t[p][3].push(q);return;}
  for(let i=0;i<word.length;i++){
   const j=i+1===word.length?q:id();t[p][ALPH.indexOf(word[i])].push(j);p=j;
  }
 }
 return {t,a,id,edge};
}
function determinize(n,start,cap){
 const states=[],idx=new Map(),t=[],a=[];
 function id(source){
  const bag=new Set(source),todo=[...bag];
  for(let j=0;j<todo.length;j++)for(const p of n.t[todo[j]][3])if(!bag.has(p)){bag.add(p);todo.push(p);}
  const v=todo.sort((x,y)=>x-y),k=v.join(",");
  if(!idx.has(k)){
   if(states.length>=cap)throw Error("DFA cap");
   idx.set(k,states.length);states.push(v);
  }
  return idx.get(k);
 }
 id(start);
 for(let i=0;i<states.length;i++){
  const u=states[i];a.push(u.some(p=>n.a[p]));
  t.push(ALPH.map((_,b)=>id(u.flatMap(p=>n.t[p][b]))));
 }
 return {t,a};
}
// Full post-image under the existing episode transducer; retain epsilon
// paths for no output. Then strip all permitted padding representations.
function image(d,cap){
 const n=nfa(cap*4),states=[],idx=new Map(),start=n.id();
 function id(st,q){
  const k=st.join(",")+":"+q;
  if(!idx.has(k)){const p=n.id();idx.set(k,p);states.push([st,q,p]);}
  return idx.get(k);
 }
 let starts=[[init,""]];
 for(let i=0;i<2;i++)starts=starts.flatMap(([st,w])=>advance(st,"0").map(([v,u])=>[v,w+u]));
 for(const [st,w] of starts)n.edge(start,w,id(st,0));
 for(let i=0;i<states.length;i++){
  const [st,q,p]=states[i];
  if(d.a[q]){
   const f=finish(st);
   if(f&&!f.hit){const e=n.id();n.a[e]=true;n.edge(p,f.out,e);}
  }
  for(let b=0;b<3;b++)
   for(const [s,w] of advance(st,ALPH[b]))if(s[3]!=="H")n.edge(p,w,id(s,d.t[q][b]));
 }
 const pred=n.t.map(()=>[]);
 n.t.forEach((v,i)=>{for(const b of [0,3])for(const q of v[b])pred[q].push(i);});
 const finals=n.a.flatMap((x,i)=>x?[i]:[]);
 for(let i=0;i<finals.length;i++)for(const p of pred[finals[i]])if(!n.a[p]){n.a[p]=true;finals.push(p);}
 const begin=new Set([start]),todo=[start];
 for(let i=0;i<todo.length;i++)for(const b of [0,3])for(const q of n.t[todo[i]][b])
  if(!begin.has(q)){begin.add(q);todo.push(q);}
 // Drop states that cannot reach a successful output. This affects cost,
 // not semantics, and avoids tracking dead delimiter guesses.
 const terminal=n.a.slice(),reverse=n.t.map(()=>[]);
 n.t.forEach((v,i)=>v.forEach(es=>es.forEach(q=>reverse[q].push(i))));
 for(let i=0;i<finals.length;i++)for(const p of reverse[finals[i]])if(!n.a[p]){n.a[p]=true;finals.push(p);}
 const live=n.a; n.a=terminal;
 n.t=n.t.map(es=>es.map(v=>v.filter(q=>live[q])));
 const raw=determinize(n,todo.filter(q=>live[q]),cap);
 const trimmed=minimize(product(raw,shape,(a,b)=>a&&b));
 A.equal(commonWord(trimmed,complement(canon)),null,"exact image left right-language domain");
 return trimmed;
}
function singleton(w){
 const n=nfa(w.length+2),p=n.id(),q=n.id();n.a[q]=true;n.edge(p,w,q);
 return determinize(n,[p],w.length+2);
}
function paddedTarget(w){
 const d=singleton(w);
 let e=0;
 for(const b of w)e=d.t[e][ALPH.indexOf(b)];
 d.t[0][0]=0;d.t[e][0]=e;
 return d;
}
// Match all continuation words through depth k. Optionally require the
// same residual in a fixed predicate DFA before merging states.
function widen(d,k,guard,cap){
 const q=product(d,guard,a=>a);
 let classes=q.a.map(Number);
 for(let j=0;j<k;j++){
  const map=new Map();
  classes=q.t.map((row,i)=>{
   const key=[classes[i],...row.map(p=>classes[p])].join(",");
   if(!map.has(key))map.set(key,map.size);
   return map.get(key);
  });
 }
 const map=new Map(),n=nfa(cap),ids=classes.map((c,i)=>{
  const key=c+":"+q.states[i][1];
  if(!map.has(key))map.set(key,n.id());
  return map.get(key);
 });
 q.t.forEach((row,i)=>{
  n.a[ids[i]] ||= q.a[i];
  row.forEach((p,b)=>n.t[ids[i]][b].push(ids[p]));
 });
 n.t=n.t.map(es=>es.map(v=>[...new Set(v)]));
 return minimize(determinize(n,[ids[0]],cap));
}
function reverseDFA(d,cap){
 const n=nfa(cap*4);d.t.forEach(()=>n.id());n.a[0]=true;
 d.t.forEach((v,p)=>v.forEach((q,b)=>n.t[q][b].push(p)));
 return minimize(determinize(n,d.a.flatMap((x,i)=>x?[i]:[]),cap));
}
function prefixLanguage(w){
 const d=singleton(w);
 let e=0;
 for(const b of w)e=d.t[e][ALPH.indexOf(b)];
 d.t[e]=[e,e,e];
 return d;
}
// A counterexample-driven frame refinement. Take the smallest total
// anchored prefix and suffix that exclude the phantom's entire cylinder
// from this round's exact pre-widening union. No excluded cylinder is
// assumed empty at another round: recompute disjointness before use.
function cylinder(join,w,cap){
 const rd=reverseDFA(join,cap);
 const live=d=>{
  const p=d.t.map(()=>[]),seen=new Set(d.a.flatMap((a,i)=>a?[i]:[])),todo=[...seen];
  d.t.forEach((v,i)=>v.forEach(j=>p[j].push(i)));
  for(let i=0;i<todo.length;i++)for(const q of p[todo[i]])if(!seen.has(q)){seen.add(q);todo.push(q);}
  return seen;
 };
 const l=live(join),r=live(rd),v=[...w].reverse().join("");
 function shortest(d,dLive,text){
  let q=0;
  for(let i=0;i<text.length;i++){
   q=d.t[q][ALPH.indexOf(text[i])];
   if(!dLive.has(q))return i+1;
  }
  return Infinity;
 }
 const pl=shortest(join,l,w),sl=shortest(rd,r,v);
 if(pl<=sl&&pl<Infinity)return {prefix:w.slice(0,pl),dfa:prefixLanguage(w.slice(0,pl))};
 if(sl<Infinity)return {suffix:w.slice(-sl),dfa:reverseDFA(prefixLanguage(v.slice(0,sl)),cap)};
 // Both one-sided anchored cylinders overlap the union, even at full
 // length. A singleton still excludes this particular invention.
 return {singleton:w,dfa:singleton(w)};
}
function literalHit(z){
 const h=episode(z.x,z.L,z.R);A(h.hit);
 const c=tape(z.x,z.L,z.R);
 for(let j=0;j<h.clock;j++)A(transition(c));
 A(c.q===3&&c.ones.has(c.head)&&!transition(c));
 return h.clock;
}
function directImage(w){
 const z=run(w);
 if(z===null)return null;
 const u=decoder(z);
 return encode(u.x,u.L,u.R);
}
function audit(){
 for(let i=0;i<4096;i++){const r=i.toString(2).replace(/0+$/,""); const w=encode("0","",r); A.equal(accept(canon,w),right9(r)); A.equal(accept(prefix101,w),r.startsWith("101"));}
 for(let n=0;n<128;n++){
  const w=encode(n%2?"1":"0",n%4?(n%16).toString(2).replace(/0+$/,""):"","101"+(n===0?"":(n%64).toString(2).replace(/0+$/,"")));
  if(!accept(canon,w))continue;
  const x=image(singleton(w),50000),v=directImage(w);
  if(v===null)A.equal(x.a.some(Boolean),false);
  else {
   A(accept(x,v));
   A.equal(commonWord(x,complement(singleton(v))),null);
  }
 }
}
const rev=w=>[...w].reverse().join("");
function tagAllowed(z){
 const {x,L,R}=z;
 return R.startsWith("101011101")||R.startsWith("101011011")||
  (x==="0"&&R.startsWith("10101"))||
  (x==="1"&&!L.startsWith("1")&&R.startsWith("1011101"))||
  (x==="0"&&!L&&R==="101");
}
function tagged(cap){
 const branches=[
  [rev("101011101")+"#",["0","1"],false],
  [rev("101011011")+"#",["0","1"],false],
  [rev("10101")+"#",["0"],false],
  [rev("1011101")+"#",["1"],true]];
 const n=nfa(cap),s=n.id(),arb=n.id();
 n.edge(s,"",arb);n.edge(arb,"0",arb);n.edge(arb,"1",arb);
 for(const [w,heads,lead0] of branches){
  const p=n.id();n.edge(arb,w,p);
  for(const x of heads){
   const q=n.id();n.a[q]=true;n.edge(p,x,q);
   if(lead0){
    const t=n.id();n.a[t]=true;n.edge(q,"0",t);n.edge(t,"0",t);n.edge(t,"1",t);
   }else{n.edge(q,"0",q);n.edge(q,"1",q);}
  }
 }
 const e=n.id();n.a[e]=true;n.edge(s,seed,e);
 const d=minimize(product(determinize(n,[s],cap),canon,(a,b)=>a&&b));
 for(let r=0;r<1024;r++)for(let l=0;l<8;l++)for(const x of ["0","1"]){
  const R=r.toString(2).replace(/0+$/,""),L=l.toString(2).replace(/0+$/,"");
  A.equal(accept(d,encode(x,L,R)),right9(R)&&tagAllowed({x,L,R}));
 }
 return d;
}
const rightAdj={t:[[0,1,3],[0,2,3],[2,2,4],[3,3,3],[4,4,4]],a:[false,false,false,false,true]};
function longTagged(cap){
 const t=Array.from({length:14},(_,i)=>i<=11?[Math.min(11,i+1),Math.min(11,i+1),i===11?12:13]:[i,i,i]);
 const width={t,a:t.map((_,i)=>i===12)};
 const keep=minimize(product(product(width,rightAdj,(a,b)=>a||b),singleton(seed),(a,b)=>a||b));
 return minimize(product(tagged(cap),keep,(a,b)=>a&&b));
}
function qualifiedTagged(cap){
 const w="101110101#0",n=nfa(cap),s=n.id(),z=n.id(),p=[n.id(),n.id()],wait=[n.id(),n.id()],end=n.id();
 n.a[z]=true;n.a[end]=true;n.edge(s,w,z);n.edge(z,"0",z);n.edge(s,w,p[0]);
 for(const x of [0,1]){
  n.edge(wait[x],"0",p[x]);
  for(const d of [0,1])n.edge(p[x],String(d),wait[d]);
  const first=n.id(),second=n.id(),third=n.id();
  n.edge(p[x],"1",first);n.edge(first,"0",second);
  n.edge(second,"0",third);n.edge(second,"1",third);
  n.edge(third,"0",end);if(x===1)n.edge(third,"1",end);
  // Missing farther left bits in a canonical tape are zeros.
  n.a[first]=n.a[second]=n.a[third]=true;
 }
 n.edge(end,"0",end);n.edge(end,"1",end);
 const good=determinize(n,[s],cap);
 const deny=product(prefixLanguage(w),good,(a,b)=>a&&!b);
 return minimize(product(longTagged(cap),deny,(a,b)=>a&&!b));
}
function search(k,layers,cap,rounds,refinements=[]){
 let bad=empty, bad1;
 for(let i=0;i<Math.max(layers,1);i++){
  bad=minimize(specialize(bad,cap));
  if(i===0)bad1=bad;
 }
 const useTags=process.env.F368_TAGGED==="1",domain=useTags?(process.env.F368_QUALIFIED==="1"?qualifiedTagged(cap):process.env.F368_LONG_FLAT==="1"?longTagged(cap):tagged(cap)):canon;
 const guard=layers?product(domain,bad,(a,b)=>a&&!b):domain;
 const both=process.env.F368_BOTH==="1",rg=both?(layers?product(reverseDFA(domain,cap),reverseDFA(bad,cap),(a,b)=>a&&!b):reverseDFA(domain,cap)):null;
 let d=singleton(seed), history=[],joins=[];
 function lineage(w){
  const trace=[];
  for(let i=history.length-1;i>0;i--){
   if(!accept(joins[i-1],w)){
    const c=cylinder(joins[i-1],w,cap);
    const {dfa,...cut}=c;
    trace.push({inventedAt:i,word:w,configuration:decoder(w),cut});break;
   }
   if(accept(history[i-1],w))continue;
   // specialize includes actual hits. Exclude these and permit only the
   // canonical target with arbitrary zero padding (see paddedTarget).
   const exactPre=specialize(paddedTarget(w),cap);
   const v=commonWord(history[i-1],product(exactPre,bad1,(a,b)=>a&&!b));
   A(v!==null); A.equal(directImage(v),w); trace.push({step:i,from:v,to:w});w=v;
  }
  return trace;
 }
 const stats=[];
 for(let i=0;i<rounds;i++){
  history.push(d);
  const h=commonWord(d,bad1);
  if(h!==null){
   const z=decoder(h),clock=literalHit(z);
   A.equal(directImage(h),null);
   return {k,layers,i,stats,prepared:{word:h,...z,clock},lineage:lineage(h)};
  }
  if(layers){
   const w=commonWord(d,bad);
   if(w!==null){
    let u=w,n=1;
    while(directImage(u)!==null&&n<=layers){u=directImage(u);n++;}
    A(n<=layers);A.equal(directImage(u),null);
    return {k,layers,i,stats,delayedPrepared:{word:w,...decoder(w),n,clock:literalHit(decoder(u))},lineage:lineage(w)};
   }
  }
  const post=image(d,cap),join=minimize(product(d,post,(a,b)=>a||b));
  A.equal(commonWord(post,complement(domain)),null,"image left certified episode tag domain");
  stats.push([d.t.length,post.t.length,join.t.length]);
  if(commonWord(post,complement(d))===null)return {k,layers,i,stats,closed:true,dfa:d};
  joins.push(join);
  d=widen(join,k,guard,cap);
  if(both){
   const other=reverseDFA(widen(reverseDFA(join,cap),k,rg,cap),cap);
   d=minimize(product(d,other,(a,b)=>a&&b));
  }
  for(const p of refinements){
   if(commonWord(join,p)!==null)continue;
   d=minimize(product(d,p,(a,b)=>a&&!b));
  }
  A.equal(commonWord(d,complement(domain)),null);
  A.equal(commonWord(join,complement(d)),null);
 }
 return {k,layers,stats,limit:rounds};
}
function refined(k,layers,cap,rounds,limit){
 const list=[],cuts=[],seen=new Set(),trail=[];
 for(let n=0;;n++){
  let r;
  try {r=search(k,layers,cap,rounds,list);}
  catch(e){if(!/ cap$/.test(e.message))throw e;return {k,layers,cap,trail,cuts,error:e.message};}
  trail.push([r.i??null,r.lineage?.at(-1)?.inventedAt??null,r.prepared?.clock??r.delayedPrepared?.clock??null]);
  if(n===limit||!r.lineage?.at(-1)?.cut)return {...r,trail,cuts};
  const cut=r.lineage.at(-1).cut,key=JSON.stringify(cut);
  A(!seen.has(key));
  seen.add(key);cuts.push(cut);
  list.push(cut.prefix?prefixLanguage(cut.prefix):cut.suffix?reverseDFA(prefixLanguage([...cut.suffix].reverse().join("")),cap):singleton(cut.singleton));
 }
}
if(require.main===module){
 audit();
 const cap=Number(process.argv[4]??100000),rounds=Number(process.argv[5]??90);
 for(const l of (process.argv[3]??"0,1,2").split(",").map(Number))
  for(const k of (process.argv[2]??"3,4,5").split(",").map(Number)){
   try{console.log(JSON.stringify(refined(k,l,cap,rounds,Number(process.argv[6]??0))));}
   catch(e){if(!/ cap$/.test(e.message))throw e;console.log(JSON.stringify({k,l,cap,error:e.message}));}
  }
}
module.exports={canon,tagged,longTagged,qualifiedTagged,tagAllowed,complement,product,nfa,determinize,widen,reverseDFA,image,singleton,directImage,search};
