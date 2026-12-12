"use strict";
// Untrusted discovery. The Lean product checker verifies closure separately.
const Q=require("node:assert/strict");const tab="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function back(q,L,R){ // R includes scanned cell
 const out=[];
 for(let i=0;i<tab.length;i++){
  const op=tab[i];
  if(op==="---"||op.charCodeAt(2)-65!==q)continue;
  const b=String(i&1);
  if(op[1]==="R"&&(L[0]??"0")===op[0])out.push([i>>1,L.slice(1),b+R]);
  if(op[1]==="L"&&(R[1]??"0")===op[0])out.push([i>>1,R[0]+L,b+R.slice(2)]);
 }
 return out.map(([q,l,r])=>[q,l.replace(/0+$/,""),r.replace(/0+$/,"")||"0"]);
}
function stop(q,L,R){
 if(q!==2)return "";
 if(!L && R.startsWith("111"))return "escape";
 if(L[0]!=="1"||R[0]!=="0")return "";
 if((R[4]??"0")==="0")return "zeroFour";
 if((R[3]??"0")!=="0")return "";
 if(R[6]==="1")return "oneSix";
 if((R[8]??"0")==="0")return "basin";
 return "";
}
function cone(n,alt=[]){
 const root=[2,("0"+"11000".repeat(n)+"10010"+(alt[0]??"")).replace(/0+$/,""),("0100"+(alt[1]??"")).replace(/0+$/,"")||"0"];
 let known=new Map(),layers=[],sinks={},pending=[root],stats={n,nodes:0},parent=new Map();
 function key(z){return z.join("#");}
 for(let i=0;pending.length&&i<5000;i++){
  const todo=[];
  for(const z of pending){
   const k=key(z);if(known.has(k))continue;known.set(k,z);todo.push(z);
  }
  if(!todo.length)break;
  layers.push(todo);pending=[];
  for(const z of todo){
   const cl=stop(...z);
   if(cl){sinks[cl]=(sinks[cl]??0)+1;continue;}
   Q(z[0]!==0||z[1]!==""||z[2]!=="0");
   const p=back(...z);
   if(!p.length)sinks.none=(sinks.none??0)+1;
   for(const v of p){if(!parent.has(key(v)))parent.set(key(v),z);pending.push(v);}
  }
 }
 return {layers,sinks,known,stats:{n,nodes:known.size,depth:layers.length-1,tail:layers.slice(-7).map(a=>a.length),sinks},parent};
}

const helper=require("node:fs").existsSync(__dirname+"/f368-regular-quotient.cjs")?".":"../../f368-stack";
const {product,complement,nfa,determinize}=require(helper+"/f368-regular-quotient.cjs");
const {commonWord,accept}=require(helper+"/f368-outer-preimage.cjs");
const {minimize}=require((helper==="."?".":"..")+"/h452-dfa-kernel.cjs");
const {domain,pre,cylinder}=require((helper==="."?".":"..")+"/h452-gate-preimage.cjs");
const cap=60000,alph="01#",empty={t:[[0,0,0]],a:[false]};
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q)),or=(a,b)=>minimize(product(a,b,(p,q)=>p||q)),minus=(a,b)=>and(a,complement(b));
const rev=w=>[...w].reverse().join("");
function shape(w,tile,min=2){
 let i=-1,n=0;
 for(let j=0;j<w.length;j++){
  let k=0;
  while(w.startsWith(tile,j+k*tile.length))k++;
  if(k>n){n=k;i=j;}
 }
 if(n<min)return [w,"",""];
 return [w.slice(0,i)+tile.repeat(min),tile,w.slice(i+n*tile.length)];
}
function collect(limit,m,tails){
 const groups=Array.from({length:6},()=>new Map());
 for(const t of tails)for(let n=0;n<=limit;n++)for(const [q,L,R] of cone(n,t).known.values()){
  const x=R[0],R0=R.slice(1);
  const a=shape(rev(R0),"00111",m),b=shape(L,"11000",m);
  const key=JSON.stringify([a,x,b]);groups[q].set(key,[a,x,b]);
 }
 return groups;
}
function asDFA(group){
 const n=nfa(cap*5),r=n.id(),e=n.id(),left=new Map(),right=new Map(),links=new Set();
 n.edge(r,"0",r);n.edge(e,"0",e);n.a[e]=true;
 for(const [a,x,b] of group.values()){
  const ka=JSON.stringify(a),kb=JSON.stringify([x,b]);
  if(!right.has(ka)){
   const q=n.id(),t=n.id();n.edge(r,a[0],q);if(a[1])n.edge(q,a[1],q);n.edge(q,a[2],t);right.set(ka,t);
  }
  if(!left.has(kb)){
   const s=n.id(),u=n.id();n.edge(s,"#"+x+b[0],u);if(b[1])n.edge(u,b[1],u);n.edge(u,b[2],e);left.set(kb,s);
  }
  const link=right.get(ka)+","+left.get(kb);
  if(!links.has(link)){links.add(link);n.edge(right.get(ka),"",left.get(kb));}
 }
 return minimize(determinize(n,[r],cap));
}
const ws=Array.from({length:32},(_,i)=>i.toString(2).padStart(5,"0"));const opts=ws.flatMap(l=>ws.map(r=>[l,r]));
const groups=collect(10,2,opts),dom=domain(false);
dom[2]=minus(minus(dom[2],cylinder([[0,0],[3,0],[8,0],[-1,1]])),cylinder([[0,0],[4,0],[-1,1]]));
const G=groups.map(asDFA),all=G.map((d,q)=>and(d,dom[q]));
function goal(){
 const n=nfa(cap),r=n.id(),p=n.id(),s=n.id(),e=n.id();
 n.edge(r,"0",r);
 for(const [,R] of opts)n.edge(r,rev(("100"+R).replace(/0+$/,""))+"#00",p);
 n.edge(p,"11000",p);
 for(const [L] of opts)n.edge(p,("10010"+L).replace(/0+$/,""),s);
 n.edge(s,"",e);n.edge(e,"0",e);n.a[e]=true;
 const d=minimize(determinize(n,[r],cap));
 return d;
}
const T=goal();let cur=all;
const pumps=new Set();
function tryRay(q,wire,runs=5) {
 const match=/^(.*?)(1{5,})(0?)#(.*)$/.exec(wire??"");
 if(!match)return;
 const [_,prefix,ones,before,after]=match;
 const suffix=before+"#"+after.replace(/0+$/,"");
 if(prefix.length<6)return;
 const key=[q,prefix,suffix].join(":");
 if(pumps.has(key))return;
 pumps.add(key);
 const z=nfa(cap),s=z.id(),u=z.id(),e=z.id();
 z.edge(s,"0",s);z.edge(s,prefix+"1".repeat(Math.max(0,ones.length-runs+1)),u);z.edge(u,"1",u);z.edge(u,suffix,e);z.edge(e,"0",e);z.a[e]=true;
 const d=minimize(determinize(z,[s],cap));
 cur[q]=or(cur[q],and(d,dom[q]));
 console.error(JSON.stringify({pump:key,ones:ones.length}));
}
Q.equal(commonWord(and(T,dom[2]),complement(cur[2])),null);
Q.equal(commonWord(T,complement(dom[2])),null);
let closed=false;
for(let round=0;round<=90;round++){
 const pp=pre(cur,dom,cap);
 const left=pp.map((d,q)=>commonWord(d,complement(cur[q])));
 Q(!accept(cur[0],"#0"), "candidate includes blank");
 console.error(JSON.stringify({round,states:cur.map(d=>d.t.length),left}));
 if(left.every(x=>x===null)){closed=true;break;}
 cur=cur.map((d,q)=>or(d,pp[q]));
 for(const [q,wire] of left.entries())tryRay(q,wire);
}
Q(closed,"predecessor closure not reached");
console.log(JSON.stringify(cur));
