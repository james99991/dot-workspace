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
function asDFA(group){
 const n=nfa(cap*8),r=n.id(),e=n.id(),left=new Map(),right=new Map();
 for(const a of "01"){n.edge(r,a,r);n.edge(e,a,e);}n.a[e]=true;
 const trie=new Map(),suffix=new Map(),pumps=new Map();
 function follow(s,w){for(const x of w){const k=s+"|"+x;if(!trie.has(k)){
   const t=n.id();n.edge(s,x,t);trie.set(k,t);
 }s=trie.get(k);}return s;}
 function prefix(s,w){for(const x of Array.from(w).reverse()){const k=s+"|"+x;if(!suffix.has(k)){
   const t=n.id();n.edge(t,x,s);suffix.set(k,t);
 }s=suffix.get(k);}return s;}
 for(const [a,x,b] of group.values()){
  const ka=JSON.stringify(a),kb=JSON.stringify([x,b]);
  if(!right.has(ka)){
   let s=follow(r,a[0]);
   if(a[1]){
    const p=s+"|"+a[1];
    if(!pumps.has(p)){const u=n.id();n.edge(s,"",u);n.edge(u,a[1],u);pumps.set(p,u);}
    s=pumps.get(p);
   }
   right.set(ka,follow(s,a[2]));
  }
  if(!left.has(kb)){
   let s=prefix(e,b[2]);
   if(b[1]){const u=n.id();n.edge(u,"",s);n.edge(u,b[1],u);s=u;}
   left.set(kb,prefix(s,"#"+x+b[0]));
  }
  n.edge(right.get(ka),"",left.get(kb));
 }
 console.error("NFA",n.t.length);
 return minimize(determinize(n,[r],cap));
}
function target(lefts){
 const n=nfa(cap),s=n.id(),p=n.id(),e=n.id();
 for(const a of "01"){n.edge(s,a,s);n.edge(e,a,e);}
 n.edge(s,rev("10100100"),p);
 n.edge(p,"0101",p);
 for(const l of lefts)n.edge(p,"#"+l,e);
 n.a[e]=true;return minimize(determinize(n,[s],cap));
}
const {padLeft,padRight}=require("./h452-fork-aa-pad.cjs");
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));

function encodedCone(L,k){
 const z=sparse(atGate(L,"10".repeat(1+2*k)+"100100"),260,18000);A(z.closed);
 const sets=Array.from({length:6},()=>new Set());
 for(const [q,a,b,w] of z.nodes){
  A(!w.includes("?")); sets[q].add(rev(w.slice(1-a))+"#"+rev(w.slice(0,1-a)));
 }
 return sets;
}
function item(word,i=0,t=""){
 const [rr,ll]=word.split("#");
 if(!t)return [[rr,"",""],ll[0],[ll.slice(1),"",""]];
 if(i<=rr.length)return [[rr.slice(0,i),t,rr.slice(i)],ll[0],[ll.slice(1),"",""]];
 const j=i-rr.length-2; A(j>=0);
 return [[rr,"",""],ll[0],[ll.slice(1,j+1),t,ll.slice(j+1)]];
}
function seed(n,lefts){
 const groups=Array.from({length:6},()=>new Map());
 for(const L of lefts){
   const series=Array.from({length:n+3},(_,k)=>encodedCone(L,k));
   for(const tip of series.slice(0,n+1)) tip.forEach((g,q)=>{
     for(const w of g){const v=item(w);groups[q].set(JSON.stringify(v),v);}
   });
   const stats=[0,0,0],miss=[];
   series[n].forEach((g,q)=>{
     for(const w of g){
       if(series[n+1][q].has(w)&&series[n+2][q].has(w)){stats[0]++;continue;}
       let found=null;
       for(let i=0;i<=w.length;i++){
          if(i===w.indexOf("#")+1)continue;
          for(const t of ["0101","1010","1111"]){
           if(!w.slice(0,i).endsWith(t)&&!w.slice(i).startsWith(t))continue;
           if([1,2].every(k=>series[n+k][q].has(w.slice(0,i)+t.repeat(k)+w.slice(i)))){
             found=item(w,i,t);break;
           }
          }
          if(found)break;
       }
       if(found){groups[q].set(JSON.stringify(found),found);stats[1]++;}
       else {stats[2]++;if(miss.length<8)miss.push([q,w]);}
     }
   });
   console.error(JSON.stringify({L,n,stats,miss}));
 }
 return groups;
}
function forbidA(){
 const n=nfa(cap),s=n.id(),p=n.id(),e=n.id();
 for(const x of "01"){n.edge(s,x,s);n.edge(e,x,e);}
 n.edge(s,"001001",p);
 n.edge(p,"01",p);
 n.edge(p,"#1111",e);
 n.a[e]=true;
 return padRight(padLeft(minimize(determinize(n,[s],cap))));
}
dom[0]=and(dom[0],complement(forbidA()));
function make(k){
 const lefts=["1110010","11100111"].map(q=>"0010"+"110".repeat(k)+q);
 const groups=seed(2,lefts);
 const d=groups.map(asDFA).map((dd,q)=>and(dd,dom[q])).map(padLeft).map(padRight);
 const p=pre(d,dom,cap);
 const holes=p.map((t,q)=>commonWord(t,complement(d[q])));
 const targetMiss=commonWord(target(lefts),complement(d[2]));
 const blank=accept(d[0],"#0");
 console.error(JSON.stringify({count:k+1,states:d.map(x=>x.t.length),holes,targetMiss,blank}));
 A(!blank&&targetMiss===null&&holes.every(x=>x===null));
 return d;
}
const a=make(3),b=make(4);
console.log(JSON.stringify(a.map((x,q)=>or(x,b[q]))));
