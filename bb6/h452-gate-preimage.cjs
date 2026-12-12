"use strict";
const A=require("node:assert/strict");
const helper=require("node:fs").existsSync(__dirname+"/f368-regular-quotient.cjs")?".":"../f368-stack";
// Replay model only. The literal gate and the supported C clamps
// are independently proved in H452Backward.lean.
const {product,complement,nfa,determinize,widen,reverseDFA,singleton}=require(helper+"/f368-regular-quotient.cjs");
const {accept,commonWord}=require(helper+"/f368-outer-preimage.cjs");
const {minimize}=require("./h452-dfa-kernel.cjs");
const alphabet=["0","1","#"];
const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const empty={t:[[0,0,0]],a:[false]};
const shape={t:[[0,0,1],[2,2,3],[2,2,3],[3,3,3]],a:[false,false,true,false]};
const meet=(a,b)=>minimize(product(a,b,(x,y)=>x&&y));
const union=(a,b)=>minimize(product(a,b,(x,y)=>x||y));
const diff=(a,b)=>minimize(product(a,b,(x,y)=>x&&!y));
const rev=w=>[...w].reverse().join("");
function emit(d,q,w){for(const b of w)q=d.t[q][alphabet.indexOf(b)];return q;}
function make(start,advance,accepts,cap){
 const states=[],idx=new Map(),t=[],a=[];
 function id(q){
  const k=JSON.stringify(q);
  if(!idx.has(k)){if(states.length>=cap)throw Error("DFA cap");
   idx.set(k,states.length);states.push(q);}
  return idx.get(k);
 }
 id(start);
 for(let i=0;i<states.length;i++){
  const q=states[i];a.push(!!accepts(q));t.push(alphabet.map(b=>id(advance(q,b))));
 }
 return minimize({t,a});
}
// Deterministic symbolic preimage under one primitive instruction.
// State geometry: before # read the right from far to near; after #
// read the scanned bit and then the left, near to far. Arbitrary
// exterior zero padding is allowed.
function preRule(d,read,w,dir,cap){
 const bad=[-1,0,""];
 const start=[0,0,""];
 return make(start,([p,q,last],b)=>{
  if(p===-1)return bad;
  if(p===0){
   if(b==="#")return dir==="R"?[1,emit(d,q,"#"+(last||"0")+w),""]:[1,emit(d,q,w+"#"),""];
   return dir==="R"?[0,emit(d,q,last),b]:[0,emit(d,q,b),""];
  }
  if(b==="#")return bad;
  if(p===1)return b===read?[dir==="R"?3:2,q,""]:bad;
  return [3,emit(d,q,b),""];
 },([p,q])=>p===3?d.a[q]:p===2?d.a[emit(d,q,"0")]:false,cap);
}
function gate(){
 return make(0,(s,b)=>{
  if(s===0)return b==="#"?1:0;
  if(b==="#")return 6;
  if(s===1)return b==="0"?2:6;
  if(s===2)return b==="0"?3:6;
  if(s===3)return b==="1"?4:6;
  if(s===4)return b==="1"?5:7;
  if(s===5)return b==="1"?4:6;
  return s;
 },s=>s===4||s===7,100);
}
// A finite exact forbidden cylinder. Missing farther bits are zero.
// Three checked clamps and a separate unbounded escape domain live in C.
function cylinder(positions,blankLeft=false,cap=60000){
 const R=positions.filter(p=>p[0]>=1),L=positions.filter(p=>p[0]<=0),n=Math.max(0,...R.map(p=>p[0]));
 const last=Math.max(-1,...L.map(p=>-p[0]));
 const bits=new Map(L.map(([i,b])=>[-i,b]));
 return make([0,"",0],([p,r,j],b)=>{
  if(p===-1)return [-1,"",0];
  if(p===0){
   if(b==="#"){
    if(R.some(([i,x])=>(r[r.length-i]??"0")!==String(x)))return [-1,"",0];
    return [1,"",0];
   }
   return [0,n?(r+b).slice(-n):"",0];
  }
  if(b==="#"||(bits.has(j)&&b!==String(bits.get(j)))||(blankLeft&&j>0&&b==="1"))return [-1,"",0];
  return [1,"",Math.min(j+1,last+1)];
 },([p,_,j])=>p===1&&j>=1&&![...bits].some(([i,x])=>i>=j&&x===1),cap);
}
const clampPatterns=[
 [[0,0],[3,0],[8,0],[-1,1]],
 [[0,0],[4,0],[-1,1]],
 [[0,0],[3,0],[6,1],[-1,1]]
];
function expandClamps(){
 const groups=Array.from({length:6},()=>[]);
 for(const fix of clampPatterns){
  const key=(q,c)=>JSON.stringify([q,...[...c].sort((a,b)=>a[0]-b[0])]);
  const init={q:2,c:new Map(fix)},seen=new Map([[key(init.q,init.c),init]]),todo=[init];
  for(let i=0;i<todo.length;i++){
   const {q,c}=todo[i];
   A(q!==0||[...c.values()].includes(1));
   for(let a=0;a<12;a++){
    const op=table[a];if(op==="---"||op.charCodeAt(2)-65!==q)continue;
    const d=op[1]==="R"?1:-1,v=+op[0];
    if(c.has(-d)&&c.get(-d)!==v)continue;
    const z={q:a>>1,c:new Map([[0,a&1],...[...c].filter(([i])=>i!==-d).map(([i,b])=>[i+d,b])])};
    const k=key(z.q,z.c);
    if(!seen.has(k)){A(seen.size<1000);seen.set(k,z);todo.push(z);}
   }
  }
  for(const z of todo)groups[z.q].push(cylinder([...z.c]));
 }
 return groups;
}
function domain(clamp){
 const all=Array(6).fill(shape);
 if(!clamp)return all;
 if(clamp==="extended"){
  const g=expandClamps();g[2].push(cylinder([[0,1],[1,1],[2,1]],true));
  return all.map((d,q)=>g[q].length?diff(d,g[q].reduce(union)):d);
 }
 const c=[...clampPatterns.map(p=>cylinder(p)),cylinder([[0,1],[1,1],[2,1]],true)];
 all[2]=diff(shape,c.reduce(union));return all;
}
function pre(ds,dom,cap){
 return dom.map((g,q)=>{
  let w=empty;
  for(const x of ["0","1"]){
   const op=table[2*q+Number(x)];
   if(op==="---")continue;
   w=union(w,preRule(ds[op.charCodeAt(2)-65],x,op[0],op[1],cap));
  }
  return meet(g,w);
 });
}
const bit=(w,i)=>w[i]??"0";
function move({q,x,L,R}){
 const op=table[2*q+Number(x)];if(op==="---")return null;
 const n=op.charCodeAt(2)-65;
 return op[1]==="R"?{q:n,x:bit(R,0),L:op[0]+L,R:R.slice(1)}:
  {q:n,x:bit(L,0),L:L.slice(1),R:op[0]+R};
}
const word=s=>rev(s.R)+"#"+s.x+s.L;
function hit(s){
 return (s.q===1||s.q===4)&&s.x==="0"&&/^0(?:11)*1(?:0|$)/.test(s.L);
}
function audit(){
 const Q=cylinder([[-3,1],[-1,0],[0,1],[1,1],[4,0]]);
 const dom=domain(false),g=gate(),base=dom.map((d,q)=>q===1||q===4?meet(d,g):empty);
 const f=pre(base,dom,10000),extra=pre(dom.map(()=>Q),dom,10000),probes=["","1","01","11","0011","100","10101","111101","000000"];
 let seen=0;
 for(let q=0;q<6;q++)for(const x of ["0","1"])for(const L of probes)for(const R of probes){
  const z={q,x,L,R},n=move(z);
  A.equal(accept(base[q],word(z)),hit(z));
  A.equal(accept(f[q],word(z)),!!n&&hit(n));
  const pad=word({...z,L:L+"000",R:R+"000"});
  A.equal(accept(f[q],pad),accept(f[q],word(z)));
  // A genuinely two-sided target so left/right transfer also tests
  // written bits near the opposite half, not only the public gate.
  const target=n=>n.x==="1"&&bit(n.L,2)==="1"&&bit(n.L,0)==="0"&&bit(n.R,0)==="1"&&bit(n.R,3)==="0";
  A.equal(accept(extra[q],word(z)),!!n&&target(n));
  A.equal(accept(extra[q],pad),accept(extra[q],word(z)));
  seen++;
 }
 return seen;
}
function complete(cap,depth,clamp){
 const dom=domain(clamp),g=gate();
 let d=dom.map((u,q)=>q===1||q===4?meet(u,g):empty);
 const stats=[];
 for(let i=0;i<=depth;i++){
  const first=accept(d[0],"#0");A(!first,"symbolic blank enters halt gate; verify raw");
  let next;
  try {next=pre(d,dom,cap).map((w,q)=>union(w,d[q]));}
  catch(e){if(!/ cap$/.test(e.message))throw e;return {clamp,depth:i,stats,error:e.message};}
  const x=next.map((p,q)=>commonWord(p,complement(d[q])));
  stats.push({i,states:d.map(p=>p.t.length),new:x});
  if(x.every(x=>x===null))return {clamp,depth:i,stats,closed:true,dfa:d};
  d=next;
 }
 return {clamp,depth,stats,closed:false};
}
const trim=x=>x.replace(/0+$/,"");
function witnesses(q,w){
 const [R,X]=w.split("#");return {q,x:X[0],L:trim(X.slice(1)),R:trim(rev(R))};
}
function backwardWiden(cap,depth,clamp,k,both,protect){
 const dom=domain(clamp),g=gate();
 let d=dom.map((u,q)=>q===1||q===4?meet(u,g):empty);
 const rg=both?dom.map(x=>reverseDFA(x,cap)):null;
 let safe=Array(6).fill(empty),w={q:0,x:"0",L:"",R:""};
 for(let i=0;i<protect;i++){
  A(w!==null&&!hit(w));
  const code=word({...w,L:trim(w.L),R:trim(w.R)});
  // Protect all zero-padding representations, not just one string.
  const n=nfa(cap),s=n.id(),p=n.id(),t=n.id();
  n.a[t]=true;n.edge(s,"0",s);n.edge(s,"",p);n.edge(p,code,t);n.edge(t,"0",t);
  const x=determinize(n,[s],cap);
  safe[w.q]=union(safe[w.q],x);
  w=move(w);
 }
 const stats=[];
 for(let i=0;i<depth;i++){
  if(accept(d[0],"#0"))return {k,both,protect,i,stats,abstractBlank:true};
  let stage="pre";
  try{
   const next=pre(d,dom,cap).map((w,q)=>union(w,d[q]));
   const extra=next.map((p,q)=>commonWord(p,complement(d[q])));
   stats.push([d.map(p=>p.t.length),next.map(p=>p.t.length)]);
   if(extra.every(x=>x===null))return {k,both,protect,i,stats,closed:true,dfa:d};
   const conflict=next.map((p,q)=>commonWord(p,safe[q]));
   if(conflict.some(x=>x!==null))return {k,both,protect,i,stats,protectedConflict:conflict.map((x,q)=>x===null?null:witnesses(q,x))};
   stage="widen";
   d=next.map((p,q)=>{
    let x=widen(p,k,dom[q],cap);
    if(both)x=meet(x,reverseDFA(widen(reverseDFA(p,cap),k,rg[q],cap),cap));
    A.equal(commonWord(p,complement(x)),null);
    A.equal(commonWord(x,complement(dom[q])),null);
    return diff(x,safe[q]);
   });
  }catch(e){if(!/ cap$/.test(e.message))throw e;return {k,both,protect,i,stats,stage,error:e.message};}
 }
 return {k,both,protect,depth,stats,closed:false};
}
if(require.main===module){
 console.log(JSON.stringify({audit:audit()}));
 const cap=Number(process.argv[2]??60000),depth=Number(process.argv[3]??30);
 if(process.argv[4]==="widen"){
  for(const k of (process.argv[5]??"3,5,7").split(",").map(Number))
   for(const p of (process.argv[6]??"0,4").split(",").map(Number))
    console.log(JSON.stringify(backwardWiden(cap,depth,true,k,process.env.H452_BOTH==="1",p)));
 }else console.log(JSON.stringify(complete(cap,depth,process.argv[4]==="extended"?"extended":process.argv[4]!=="bare")));
}
module.exports={domain,gate,cylinder,pre,complete,backwardWiden,move,hit,word};
