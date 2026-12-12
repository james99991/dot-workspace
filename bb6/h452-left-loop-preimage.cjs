"use strict";
const A=require("node:assert/strict");
const helper=require("node:fs").existsSync(__dirname+"/f368-regular-quotient.cjs")?".":"../f368-stack";
const {product,complement,nfa,determinize}=require(helper+"/f368-regular-quotient.cjs");
const {accept,commonWord}=require(helper+"/f368-outer-preimage.cjs");
const {minimize}=require("./h452-dfa-kernel.cjs");
const {tile,make}=require("./h452-tile-loop-probe.cjs");
const {domain,gate,cylinder,pre,move,word}=require("./h452-gate-preimage.cjs");
const alphabet=["0","1","#"];
const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const empty={t:[[0,0,0]],a:[false]};
const meet=(a,b)=>minimize(product(a,b,(x,y)=>x&&y));
const union=(a,b)=>minimize(product(a,b,(x,y)=>x||y));
function emit(d,q,w){for(const b of w)q=d.t[q][alphabet.indexOf(b)];return q;}
function loops(q,dir){
 const result=[];
 function rec(t,visit,ins,out){
  for(const x of ["0","1"]){
   const op=table[2*t+Number(x)];
   if(op[1]!==dir)continue;
   const dest=op.charCodeAt(2)-65;
   if(dest===q)result.push({input:ins+x,output:out+op[0]});
   else if(!visit.includes(dest))rec(dest,[...visit,dest],ins+x,out+op[0]);
  }
 }
 rec(q,[q],"","");return result;
}
// Exact preimage of zero or more repeats of one fixed left-going
// loop. Consuming each input block on the old left appends its
// written word to the reversed right of the target reader.
function star(d,{input,output},cap){
 const N=nfa(4*cap),txt=[],ids=new Map();
 function id(phase,q,k=0){
  const key=[phase,q,k].join(",");
  if(!ids.has(key)){ids.set(key,N.id());txt.push([phase,q,k]);}
  return ids.get(key);
 }
 const root=id("right",0);
 for(let i=0;i<txt.length;i++){
  const [p,q,k]=txt[i];
  if(p==="right"){
   for(const b of ["0","1"])N.edge(i,b,id("right",emit(d,q,b)));
   N.edge(i,"#",id("loop",q,0));
  }else if(p==="loop"){
   if(k===0)N.edge(i,"",id("head",emit(d,q,"#")));
   if(k+1===input.length)N.edge(i,input[k],id("loop",emit(d,q,output),0));
   else N.edge(i,input[k],id("loop",q,k+1));
  }else if(p==="head"||p==="copy"){
   for(const b of ["0","1"])N.edge(i,b,id("copy",emit(d,q,b)));
   N.a[i]=p==="head"?d.a[emit(d,q,"0")]:d.a[q];
  }else A.fail("invalid phase");
 }
 // Exterior zero padding at EOF is implicit; acceptance may finish
 // by reading only virtual zeros. Sound because target predicates
 // are themselves invariant under that same padding.
 const predecessors=N.t.map(()=>[]);
 N.t.forEach((v,i)=>{for(const b of [0,3])for(const q of v[b])predecessors[q].push(i);});
 let finals=N.a.flatMap((x,i)=>x?[i]:[]);
 for(let i=0;i<finals.length;i++)for(const p of predecessors[finals[i]])if(!N.a[p]){
  N.a[p]=true;finals.push(p);
 }
 // Initial zeros on the reversed right tape are already tolerated
 // by d. No right symbols are removed by a left loop.
 return minimize(determinize(N,[root],cap));
}
// Positive repetitions of one right-going cycle. Guess the target
// head while reading reversed right. The last cycle is missing its
// old scanned bit until after the marker. Right exterior zero padding
// is handled by zero-closure of the initial NFA states.
function starRight(d,{input,output},cap){
 const N=nfa(4*cap),txt=[],ids=new Map(),r=[...input].reverse().join(""),w=[...output].reverse().join("");
 function id(phase,q,k=0){
  const key=[phase,q,k].join(",");
  if(!ids.has(key)){ids.set(key,N.id());txt.push([phase,q,k]);}
  return ids.get(key);
 }
 const root=id("right",0);
 for(let i=0;i<txt.length;i++){
  const [p,q,k]=txt[i];
  if(p==="right"){
   for(const b of ["0","1"]){
    N.edge(i,b,id("right",emit(d,q,b)));
    N.edge(i,b,id("cycle",emit(d,q,"#"+b),0));
   }
  }else if(p==="cycle"){
   if(k+1===r.length){
    N.edge(i,r[k],id("cycle",emit(d,q,w),0));
    N.edge(i,"#",id("oldHead",emit(d,q,w)));
   }else N.edge(i,r[k],id("cycle",q,k+1));
  }else if(p==="oldHead"){
   N.edge(i,input[0],id("left",q));
  }else if(p==="left"){
   for(const b of ["0","1"])N.edge(i,b,id("left",emit(d,q,b)));
   N.a[i]=d.a[q];
  }else A.fail("invalid phase");
 }
 const from=[root],seen=new Set(from);
 for(let i=0;i<from.length;i++)for(const p of N.t[from[i]][0])
  if(!seen.has(p)){seen.add(p);from.push(p);}
 return union(d,minimize(determinize(N,from,cap)));
}
// A single symbolic round with arbitrary interleaving of same-mode
// blocks in one direction, not merely repetitions of ONE block.
function choice(d,tiles,cap,right=false){
 if(!tiles.length)return d;
 const N=nfa(4*cap),txt=[],ids=new Map();
 const table=tiles.map(t=>right?{
  input:[...t.input].reverse().join(""),output:[...t.output].reverse().join("")
 }:t);
 function id(phase,q,k=0,z=0){
  const key=[phase,q,k,z].join(",");
  if(!ids.has(key)){ids.set(key,N.id());txt.push([phase,q,k,z]);}
  return ids.get(key);
 }
 const root=id("right",0);
 for(let i=0;i<txt.length;i++){
  const [p,q,k,z]=txt[i];
  if(p==="right"){
   for(const b of ["0","1"]){
    N.edge(i,b,id("right",emit(d,q,b)));
    if(right)N.edge(i,b,id("boundary",emit(d,q,"#"+b)));
   }
   if(!right)N.edge(i,"#",id("boundary",q));
  }else if(p==="boundary"){
   if(!right)N.edge(i,"",id("head",emit(d,q,"#")));
   for(let j=0;j<table.length;j++)N.edge(i,"",id("block",q,j,0));
  }else if(p==="block"){
   const a=table[k];
   if(z+1===a.input.length){
    N.edge(i,a.input[z],id("boundary",emit(d,q,a.output)));
    if(right)N.edge(i,"#",id("checkHead",emit(d,q,a.output),k));
   }else N.edge(i,a.input[z],id("block",q,k,z+1));
  }else if(p==="checkHead"){
   N.edge(i,table[k].input.at(-1),id("copy",q));
  }else if(p==="head"||p==="copy"){
   for(const b of ["0","1"])N.edge(i,b,id("copy",emit(d,q,b)));
   N.a[i]=p==="head"?d.a[emit(d,q,"0")]:d.a[q];
  }else A.fail("invalid phase");
 }
 if(right){
  const from=[root],seen=new Set(from);
  for(let i=0;i<from.length;i++)for(const p of [...N.t[from[i]][0],...N.t[from[i]][3]])
   if(!seen.has(p)){seen.add(p);from.push(p);}
  return union(d,minimize(determinize(N,from,cap)));
 }
 const pred=N.t.map(()=>[]);
 N.t.forEach((v,i)=>{for(const b of [0,3])for(const q of v[b])pred[q].push(i);});
 let finals=N.a.flatMap((x,i)=>x?[i]:[]);
 for(let i=0;i<finals.length;i++)for(const p of pred[finals[i]])if(!N.a[p]){
  N.a[p]=true;finals.push(p);
 }
 return minimize(determinize(N,[root],cap));
}
const extras=Array.from({length:6},(_,q)=>({L:make(q,"L",9).slice(0,2),R:make(q,"R",9).slice(0,2)}));
function audit(){
 const table=Array.from({length:6},(_,q)=>({left:loops(q,"L"),right:loops(q,"R")}));
 let checked=0;
 const g=gate();
 for(let q=0;q<6;q++){
  const base=(q===1||q===4)?g:empty;
  const twoSided=cylinder([[-4,1],[-1,1],[0,0],[1,1],[3,0]]);
  for(const [dir,ls,operator] of [["L",[...table[q].left,...extras[q].L],star],["R",[...table[q].right,...extras[q].R],starRight]])for(const l of ls){
   // Test both the actual gate at the relevant mode and independent
   // pure left targets, so modes that do not initiate the gate still
   // exercise the transducer's accepting branches.
   for(const G of [base,g,twoSided]){
    const d=operator(G,l,30000),D=choice(G,[l],30000,dir==="R");
    A.equal(commonWord(d,complement(D)),null);
    A.equal(commonWord(D,complement(d)),null);
    for(const x of ["0","1"])for(const other of ["","1","1011","00001"])
    for(const tail of ["","0","01","010","0000110","111","1011"])
    for(let k=0;k<8;k++){
     const swept=x+l.input.repeat(k)+tail;
     const c={q,x:swept[0],L:dir==="L"?swept.slice(1):other,R:dir==="R"?swept.slice(1):other};
     let t=c,hit=false;
     for(let i=0;i<=swept.length+3;i++){
      if(accept(G,word(t)))hit=true;
      const side=dir==="L"?t.L:t.R;
      if(!(t.x+side+"0".repeat(l.input.length)).startsWith(l.input))break;
      for(let j=0;j<(l.clock??l.input.length);j++){t=move(t);A(t);}
      A.equal(t.q,q);
     }
     A.equal(accept(d,word(c)),hit);
     checked++;
    }
   }
  }
 }
 let combinationChecks=0;
 for(let q=0;q<6;q++)for(const [dir,rows] of [["L",[...table[q].left,...extras[q].L]],["R",[...table[q].right,...extras[q].R]]]){
  if(rows.length<2)continue;
  const C=choice(g,rows,30000,dir==="R");
  for(const a of rows)for(const b of rows)for(const tail of ["","0010","011","10110"]){
   const swept=a.input+b.input+a.input+tail, other="001011";
   const c={q,x:swept[0],L:dir==="L"?swept.slice(1):other,R:dir==="R"?swept.slice(1):other};
   const queue=[c],seen=new Set();let hit=false;
   for(let i=0;i<queue.length;i++){
    const t=queue[i],key=word(t);if(seen.has(key))continue;seen.add(key);
    if(accept(g,key))hit=true;
    for(const l of rows){
     const side=dir==="L"?t.L:t.R;
     if(!(t.x+side+"0".repeat(l.input.length)).startsWith(l.input))continue;
     let v=t;for(let j=0;j<(l.clock??l.input.length);j++){v=move(v);A(v);}
     A.equal(v.q,q);queue.push(v);
    }
   }
   A.equal(accept(C,word(c)),hit);
   combinationChecks++;
  }
 }
 return {checked,combinationChecks,table,mixedCount:extras.reduce((n,x)=>n+x.L.length+x.R.length,0)};
}
function accelerate(cap,depth,clamp=true,onlyE=false,both=false,mixed=false,combine=false){
 const dom=domain(clamp),g=gate(),tbl=dom.map((_,q)=>onlyE?(q===4?loops(q,"L").filter(x=>x.input==="011"):[]):loops(q,"L"));
 let d=dom.map((u,q)=>q===1||q===4?meet(u,g):empty);
 const stats=[];
 for(let i=0;i<=depth;i++){
  A(!accept(d[0],"#0"),"short blank belongs to tested bad closure; verify literal");
  let next;
  try {
   // pre is exact for literal one-step edges. Stars may skip over
   // a C clamp inside the loop, hence are a safe overapproximation
   // of the clamped graph (exact in the unclamped graph).
   next=pre(d,dom,cap).map((w,q)=>{
    if(combine){
     const a=choice(d[q],[...tbl[q],...extras[q].L],cap,false);
     const b=choice(d[q],[...loops(q,"R"),...extras[q].R],cap,true);
     return meet(dom[q],union(w,union(a,b)));
    }
    let z=tbl[q].reduce((z,l)=>union(z,star(d[q],l,cap)),union(w,d[q]));
    if(both)for(const l of loops(q,"R"))z=union(z,starRight(d[q],l,cap));
    if(mixed)for(const [ls,starOp] of [[extras[q].L,star],[extras[q].R,starRight]])for(const l of ls)z=union(z,starOp(d[q],l,cap));
    return meet(dom[q],z);
   });
  } catch(e){if(!/ cap$/.test(e.message))throw e;return {clamp,onlyE,both,mixed,combine,i,stats,error:e.message};}
  const x=next.map((p,q)=>commonWord(p,complement(d[q])));
  stats.push([i,d.map(p=>p.t.length),x]);
  if(x.every(x=>x===null))return {clamp,onlyE,both,mixed,combine,i,stats,closed:true,dfa:d};
  d=next;
 }
 return {clamp,onlyE,both,mixed,combine,depth,stats,closed:false};
}
if(require.main===module){
 console.log(JSON.stringify(audit()));
 console.log(JSON.stringify(accelerate(Number(process.argv[2]??60000),Number(process.argv[3]??30),process.argv[4]==="extended"?"extended":process.argv[4]!=="bare",process.argv[5]==="onlyE",["both","mixed"].includes(process.argv[5]),process.argv[5]==="mixed",process.argv[5]==="choice")));
}
module.exports={star,starRight,choice,loops,accelerate};
