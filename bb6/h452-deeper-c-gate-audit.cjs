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
function prove(p,max=50,cap=3000){
 const D=new Map(),add=(k,d,w)=>{if(!D.has(k))D.set(k,[d,w]);};
 add(key(p),0,p);
 for(const [k,[d,q]] of D){
  if(hitBlank(q))return null;
  if(D.size>cap)return null;
  for(const s of parents(q)){
    const k=key(s);
    if(D.has(k))continue;
    if(d===max)return null;
    add(k,d+1,s);
  }
 }
 return {size:D.size,depth:Math.max(...Array.from(D.values(),v=>v[0]))};
}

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
 return {closed:true,size:D.size,depth:deep,dead,clamps};
}
function atGate(l,r){const w=[...l].reverse().join("");return [2,1-w.length,r.length,w+r];}

function orderRoot([q,L,R,w]){return [q,[...w].flatMap((b,i)=>b==="?"?[]:[[i+L,b]])];}
function orderParents([q,ps]){
 return table.flatMap(h=>{
  if(h.to!==q||ps.some(([i,b])=>i===-h.d&&b!==h.w))return [];
  return [[h.from,[[0,h.read],...ps.filter(x=>x[0]!==-h.d).map(([i,b])=>[i+h.d,b])]]];
 });
}
function orderClosed(p,cap=30000){
 const repr=p=>JSON.stringify(p), root=orderRoot(p), seen=new Map([[repr(root),root]]);
 for(const [k,q] of seen){
  if(q[0]===0&&q[1].every(x=>x[1]==="0")||seen.size>cap)return null;
  for(const z of orderParents(q)){
    const k=repr(z);if(!seen.has(k))seen.set(k,z);
  }
 }
 return [...seen.values()];
}
const reports=[], cert=[];
for(const L of ["110010","1110010","1100111","11100111"]){
 let todo=["10011","10110","10111"],exclude=[];
 for(let i=5;i<=12;i++){
  const fail=[];
  for(const R of todo){
   const p=atGate(L,R),b=sparse(p,140,2500);
   if(!b.closed){fail.push(R);continue;}
   const order=orderClosed(p);
   if(order===null)throw Error(JSON.stringify({L,R,b,orderedFailed:true}));
   exclude.push(R);cert.push({L,R,patterns:order,depth:b.depth});
  }
  if(i===12){reports.push({L,exclude,remaining:fail});break;}
  todo=fail.flatMap(p=>[p+"0",p+"1"]);
 }
}
console.error(JSON.stringify({sizes:reports.map(x=>[x.L,x.exclude.length,x.remaining.length]),cones:cert.length,rows:cert.reduce((s,x)=>s+x.patterns.length,0),max:Math.max(...cert.map(x=>x.patterns.length)),longest:Math.max(...cert.map(x=>x.depth))}));

const mode=process.argv[2];
if(mode==="json")console.log(JSON.stringify({reports,cert}));
if(mode==="lean"){
 const L=process.argv[3]??"110010";const limit=Number(process.argv[4]??12);
 const chosen=cert.filter(x=>x.L===L&&x.R.length<=limit);
 const leanPat=([q,ps])=>"⟨."+"ABCDEF"[q]+",["+ps.map(([i,b])=>"("+i+","+(b==="1"?"true":"false")+")").join(",")+"]⟩";
 console.log("import H452Backward\nnamespace BB6.H452.DeepGate.L"+L+"\nopen BB6.H452.Backward\nset_option maxHeartbeats 0\nset_option maxRecDepth 32768");
 for(const c of chosen){
  const n="r"+c.R, g="s"+c.R;
  console.log("def "+n+" : Pat := "+leanPat(c.patterns[0]));
  console.log("def "+g+" : List Pat := "+n+" :: ["+c.patterns.slice(1).map(leanPat).join(",\n")+"]");
  console.log("theorem "+g+"OK : certificateOK "+g+" = true := by decide +kernel");
  console.log("theorem "+n+"Absent {s : Cfg} (hr : Reach s) : ¬ patternHolds "+n+" s := certificateSound "+g+" "+g+"OK hr "+n+" (by simp ["+g+"])");
 }
 console.log("end BB6.H452.DeepGate.L"+L);
}
