"use strict";
const A=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g).flatMap((op,i)=>op==="---"?[]:[{from:i>>1,read:String(i%2),to:op.charCodeAt(2)-65,d:op[1]==="R"?1:-1,w:op[0]}]);
const pat=(q,L,R,word)=>[q,L,R,word];
const key=([q,L,R,w])=>q+";"+L+";"+R+";"+w;
function get([q,L,R,w],x){return x<L||x>R?"?":w[x-L];}
function normalize(q,L,R,w){
 const f=w.search(/[01]/);if(f<0)return [q,0,-1,""];const s=w.length-w.match(/[?]*$/)[0].length;
 return [q,L+f,L+s-1,w.slice(f,s)];
}
function parents(p) {
 const [q,L,R,w]=p;
 return table.flatMap(h=>{
   if(h.to!==q)return [];
   const old=get(p,-h.d);if(old!=="?"&&old!==h.w)return [];
   const a=Math.min(0,L+h.d),b=Math.max(0,R+h.d);let t="";
   for(let j=a;j<=b;j++)t+=j===0?h.read:get(p,j-h.d);
   return [normalize(h.from,a,b,t)];
 });
}
const hitBlank=([q,L,R,w])=>q===0&&!w.includes("1");
const allClamps=[
 [[0,"0"],[-1,"1"],[3,"0"],[8,"0"]],
 [[0,"0"],[-1,"1"],[4,"0"]],
 [[0,"0"],[-1,"1"],[3,"0"],[6,"1"]],
];
function implies(z,c){return c.every(([j,b])=>get(z,j)===b);}
function clamp(z){return z[0]===2&&allClamps.some(c=>implies(z,c));}
function sparse(p,max=120,cap=16000){
 const D=new Map(),add=(k,d,w)=>{if(!D.has(k))D.set(k,[d,w]);};
 add(key(p),0,p);
 let limit=null,deep=0,dead=0,clamps=0;
 for(const [k,[d,q]] of D){
  deep=Math.max(d,deep);
  if(hitBlank(q))return {closed:false,limit:"blank",z:q,d};
  if(D.size>cap)return {closed:false,limit:"cap",size:D.size,depth:deep};
  if(clamp(q)){clamps++;continue;}
  let pp=parents(q);
  if(pp.length===0)dead++;
  for(const s of pp){
     const k=key(s);
     if(D.has(k))continue;
     if(d===max)return {closed:false,limit:"depth",size:D.size,z:q,depth:deep};
     add(k,d+1,s);
  }
 }
 return {closed:true,size:D.size,depth:deep,dead,clamps,nodes:[...D.values()].map(x=>x[1])};
}
function atGate(l,r){const w=[...l].reverse().join("");return [2,1-w.length,r.length,w+r];}

const Q=A;
const pick=(here,there)=>require("node:fs").existsSync(__dirname+"/"+here)?here:there;
const {nfa,determinize,product,complement}=require(pick("./f368-regular-quotient.cjs","../../f368-stack/f368-regular-quotient.cjs"));
const {commonWord,accept}=require(pick("./f368-outer-preimage.cjs","../../f368-stack/f368-outer-preimage.cjs"));
const {minimize}=require(pick("./h452-dfa-kernel.cjs","../h452-dfa-kernel.cjs"));const {pre,domain,cylinder}=require(pick("./h452-gate-preimage.cjs","../h452-gate-preimage.cjs"));
const cap=60000,rev=s=>[...s].reverse().join("");
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q)),minus=(a,b)=>and(a,complement(b));
const dom=domain(false);
for(const c of allClamps)dom[2]=minus(dom[2],cylinder(c.map(([i,b])=>[i,+b])));
const lefts=["00110010","001100111"];
function shape(w,tiles,thr){
 let best=[-1,0,""];
 for(const t of tiles)for(let i=0;i<w.length;i++){
  let k=0;while(w.startsWith(t,i+k*t.length))k++;
  if(k>=thr&&k*t.length>best[1]*best[2].length)best=[i,k,t];
 }
 const [i,k,t]=best;
 if(i<0)return [w,"",""];
 return [w.slice(0,i)+t.repeat(thr),t,w.slice(i+k*t.length)];
}
function collect(limit,m,ls,rs,focus=lefts){
 const groups=Array.from({length:6},()=>new Map());
 for(const L of focus)for(let k=0;k<=limit;k++){
  const z=sparse(atGate(L,"10".repeat(1+2*k)+"100100"),260,15000);
  Q(z.closed);
  for(const [q,a,b,w] of z.nodes){
   const h=w[-a],r=w.slice(-a+1),l=rev(w.slice(0,-a));
   Q(!w.includes("?"));
   const aa=shape(rev(r),rs,m),bb=shape(l,ls,m),v=[aa,h,bb];
   groups[q].set(JSON.stringify(v),v);
  }
 }
 return groups;
}
function asDFA(group){
 const n=nfa(cap*5),r=n.id(),e=n.id(),left=new Map(),right=new Map();
 for(const a of "01"){n.edge(r,a,r);n.edge(e,a,e);}n.a[e]=true;
 for(const [a,x,b] of group.values()){
  const ka=JSON.stringify(a),kb=JSON.stringify([x,b]);
  if(!right.has(ka)){
   const q=n.id(),t=n.id();n.edge(r,a[0],q);if(a[1])n.edge(q,a[1],q);n.edge(q,a[2],t);right.set(ka,t);
  }
  if(!left.has(kb)){
   const s=n.id(),u=n.id();n.edge(s,"#"+x+b[0],u);if(b[1])n.edge(u,b[1],u);n.edge(u,b[2],e);left.set(kb,s);
  }
  n.edge(right.get(ka),"",left.get(kb));
 }
 return minimize(determinize(n,[r],cap));
}
function target(focus=lefts){
 const n=nfa(cap),s=n.id(),p=n.id(),e=n.id();
 for(const a of "01"){n.edge(s,a,s);n.edge(e,a,e);}
 n.edge(s,rev("10100100"),p);
 n.edge(p,"0101",p);
 for(const l of focus)n.edge(p,"#"+l,e);
 n.a[e]=true;return minimize(determinize(n,[s],cap));
}
function search(lim,m,ls,rs){
 const groups=collect(lim,m,ls,rs),g=groups.map(asDFA),all=g.map((d,q)=>and(d,dom[q]));
 const p=pre(all,dom,cap);
 const extra=p.map((d,q)=>commonWord(d,complement(all[q])));
 const c=commonWord(target(),complement(all[2]));
 const result={lim,m,ls,rs,sizes:all.map(z=>z.t.length),extra,targetMiss:c,blank:accept(all[0],"#0")};
 if(!c&&extra.every(x=>x===null)&&!result.blank){result.closed=true;}
 return result;
}
module.exports={collect,asDFA,dom,pre,cap,commonWord,accept,product,complement,minimize,and,target};
if(require.main!==module) return;
const result=search(6,1,["1111"],["0101","1010"]);
Q(result.closed);
console.error(JSON.stringify(result));
if(process.argv[2]==="json") {
 const gs=collect(6,1,["1111"],["0101","1010"]);
 console.log(JSON.stringify(gs.map((g,q)=>and(asDFA(g),dom[q]))));
}
