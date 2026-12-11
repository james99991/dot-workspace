"use strict";
const A=require("node:assert/strict");
const {encode,decoder,accept,run,guardedCandidate,specialize,minimize,commonWord}=require("./f368-outer-preimage.cjs");
const {sweep,tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const P="101",K="011101",T="01",THIN="10110",symbols=["0","1","#"];
const key=(s)=>JSON.stringify(s);
function make(start,next,accepting){
 const ss=[], ids=new Map(),t=[],a=[];
 function id(s){const k=key(s);if(!ids.has(k)){ids.set(k,ss.length);ss.push(s);}return ids.get(k);}
 id(start);
 for(let i=0;i<ss.length;i++){a.push(accepting(ss[i]));t.push(symbols.map(b=>id(next(ss[i],b))));}
 return {t,a,ss};
}
function pair(d,e){
 const s=make([0,0],(s,b)=>{const i=symbols.indexOf(b);return [d.t[s[0]][i],e.t[s[1]][i]];},s=>d.a[s[0]]&&e.a[s[1]]);
 return minimize(s);
}
function casesAutomaton(phase,repair){
 // Parser of the right word in *head-outward* order, before
 // reversing its automaton for the spatial whole-tape representation.
 // n counts completed AW groups (cap at 2). r counts pending A tokens
 // (cap at 3). Bad describes other A/W arrangements before first P.
 function token(o,x){
  const [n,r,bad,sep,w,q,m]=o;
  const h=q.length<3?q+x:q;
  if(sep===2)return o;
  const states=[{A:1},{W:2},{A:3},{A:4},{W:3},{}];
  const mm=states[m][x]??5;
  if(sep===1)return x==="P"?[n,r,bad,2,w,h,m]:[n,r,bad,1,w||x,h,m];
  if(x==="P")return [n,r,bad,1,"",h,m];
  return x==="A"?[n,Math.min(r+1,3),bad,sep,w,h,mm]:
   [Math.min(n+1,2),0,bad||r!==1,sep,w,h,mm];
 }
 function next(s,b){
  if(b==="#")return ["X"];
  const [m,o]=s;
  if(m==="X")return s;
  if(m==="p0")return b==="1"?["p1",o]:["X"];
  if(m==="p1")return b==="0"?["p2",o]:["X"];
  if(m==="p2")return b==="1"?["t",o]:["X"];
  if(m==="t")return [b==="0"?"a":"x",o];
  if(m==="a")return b==="1"?["t",token(o,"A")]:["X"];
  if(m==="x")return [b==="0"?"p":"w0",o];
  if(m==="p")return b==="1"?["t",token(o,"P")]:["X"];
  if(m==="w0")return b==="0"?["w1",o]:["X"];
  if(m==="w1")return b==="1"?["t",token(o,"W")]:["X"];
  throw Error(m);
 }
 function classify(s){
  if(s[0]!=="t")return 0;
  const [n,r,bad,sep,w,q,m]=s[1];
  if(sep===0){
   if(!phase)return 1;
   if(q==="")return 4;
   if(q.startsWith("AW"))return 5;
   if(q==="AAW")return 6;
   return 0;
  }
  if(sep===2)return 0;
  if(repair&&m===3)return 3;
  if(bad)return 0;
  if(n>0&&r===0)return 2;
  if(n===1&&r===2&&w==="W")return 3;
  return 0;
 }
 const rs=make(["p0",[0,0,false,0,"","",0]],next,()=>false);
 const p=[];for(let i=0;i<rs.t.length;i++)for(let b=0;b<2;b++)(p[rs.t[i][b]]??=[[],[]])[b].push(i);
 const initial=[];for(let i=0;i<rs.ss.length;i++)if(classify(rs.ss[i]))initial.push([i,classify(rs.ss[i])]);
 // Add start-state loops for infinitely padded far-right zeros.
 const start=["R",initial,true];
 function backwards(s,b){
  const [m,q,blank]=s;
  if(m==="X")return s;
  if(m==="R"){
   if(b==="#"){const k=q.find(([i,k])=>i===0)?.[1];return k?["H",k]:["X"];}
   if(blank&&b==="0")return s;
   const dest=new Set();
   for(const [i,k] of q)for(const l of (p[i]?.[+b]??[]))dest.add(8*l+k);
   if(dest.size===0)return ["X"];
   return ["R",[...dest].sort((a,b)=>a-b).map(v=>[v>>3,v&7]),false];
  }
  if(m==="H")return b==="0"?[q===1?"free":q===2?"ali":q===5?"deck":q===6?"bank0":"zeros",0]:["X"];
  if(b==="#")return ["X"];
  if(m==="free")return s;
  if(m==="deck")return q===0?(b==="1"?["free",0]:["deck",1]):b==="1"?["X"]:s;
  if(m==="bank0")return b==="0"?["bank",0]:["X"];
  if(m==="bank")return b==="1"?["free",0]:s;
  if(m==="zeros")return b==="0"?s:["X"];
  if(m==="ali"){
   if(q===0&&b==="0")return ["zeros",0];
   if(q===0&&b==="1")return ["ali",1];
   if(q===5)return b==="0"?["ali",5]:["X"];
   return b==="10101"[q]?["ali",q+1]:["X"];
  }
  throw Error(m);
 }
 return minimize(make(start,backwards,s=>s[0]==="free"||s[0]==="zeros"||s[0]==="deck"||s[0]==="ali"&&[0,5].includes(s[1])));
}
function sum(d,e){
 const s=make([0,0],(s,b)=>{const i=symbols.indexOf(b);return [d.t[s[0]][i],e.t[s[1]][i]];},s=>d.a[s[0]]||e.a[s[1]]);
 return minimize(s);
}
function longSeam(){
 const w=encode("0","1",P+K);
 return make([0,0],(p,b)=>{
  const [i,g]=p;
  if(i<0)return p;
  if(i<w.length){
   if(i===0&&b==="0")return p;
   return b===w[i]?[i+1,0]:[-1,0];
  }
  if(b==="#")return [-1,0];
  // Read at least two 01 pairs, then an arbitrary number; accept
  // optional far-left zero padding without allowing a late 1.
  if(i===w.length+1)return b==="0"?p:[-1,0];
  if(g%2===0)return b==="0"?[i,Math.min(g+1,5)]:[-1,0];
  if(b==="1")return [i,Math.min(g+1,4)];
  return g>=5?[i+1,0]:[-1,0];
 },p=>p[0]===w.length+1||p[0]===w.length&&p[1]>=4);
}
function cleanLeft(strict){
 // Ignore the right here. After mandatory A0 head bit, permit an
 // optional lone seam bit, then a word of aligned 0b pairs.
 // Each actual digit word starts with 1; padding is a zero suffix.
 // Strict uses the observed end shape: 11 or a final 0111,
 // and at least two intervening ones between zero digits.
 // The deterministic part distinguishes digit runs from trailing
 // blank padding by deferring the first zero until another digit.
 function normalized(q,b){
  const [m,o,n,w,z]=q;
  if(m==="R")return b==="#"?["H"]:q;
  if(m==="H")return b==="0"?["L",false,0,false,0]:["X"];
  if(m==="X"||b==="#")return ["X"];
  if(m==="L")return b==="1"?["Z",false,0,true,0]:["D",false,0,false,0];
  if(m==="Z")return b==="0"?["D",o,n,w,z]:["X"];
  if(b==="0")return ["Z",o,n,w,Math.min(2,z+1)];
  if(z&&(n===0||z>=2||o&&n<2))return ["X"];
  return ["Z",o||z>0,z?1:Math.min(4,n+1),w,0];
 }
 function end(q){
  const [m,o,n,w]=q;
  if(m==="L")return true;
  if(m!=="Z"&&m!=="D")return false;
  if(n===0)return !w;
  return strict?(!o&&n===2||o&&n===3):n>=2;
 }
 return minimize(make(["R"],normalized,end));
}
function epis(u){
 let v=sweep(u.x,u.L,u.R),ticks=v.clock;
 while(!v.hit&&v.R.startsWith(THIN)){v=sweep(v.x,v.L,v.R);ticks+=v.clock;}
 return {...v,ticks};
}
function paddedSingleton(w){
 return make(0,(k,b)=>{
  if(k<0)return -1;
  if(k===0&&b==="0")return 0;
  if(k===w.length)return b==="0"?k:-1;
  return b===w[k]?k+1:-1;
 },k=>k===w.length);
}
function fixedRightAllLeft(x,R){
 const w=encode(x,"",R);
 return make(0,(k,b)=>{
  if(k<0)return -1;
  if(k===0&&b==="0")return 0;
  if(k===w.length)return b==="#"?-1:k;
  return b===w[k]?k+1:-1;
 },k=>k===w.length);
}
function parentTest(C){
 const empty={t:[[0,0,0]],a:[false]};
 const bad=specialize(empty,180000,C);
 A.equal(commonWord(C,{t:bad.t,a:bad.a.map(x=>!x)}),null);
 const R0="101010111010101";
 const block=specialize(fixedRightAllLeft("0",R0),180000,C);
 const allParent=commonWord(C,{t:block.t,a:block.a.map(x=>!x)});
 if(allParent!==null){
  const v=run(allParent);A(v!==null&&decoder(v).R===R0);
 }
 console.log(JSON.stringify({parentAnyLeft:{R:R0,states:block.t.length,predecessor:allParent===null?null:decoder(allParent)}}));
 for(const left of ["","0101"]){
  const z={x:"0",L:left,R:"101010111010101"}, w=encode(z.x,z.L,z.R);
  const a=specialize(paddedSingleton(w),180000,C);
  const p=commonWord(C,{t:a.t,a:a.a.map(x=>!x)});
  if(p!==null){
   const out=run(p);
   A(out!==null&&accept(paddedSingleton(w),out));
   A.deepEqual(epis(decoder(p)).L,z.L);
   A.deepEqual(epis(decoder(p)).R,z.R);
  }
  console.log(JSON.stringify({parent:{target:z,states:a.t.length,predecessor:p===null?null:decoder(p)}}));
 }
}
const neg=d=>({t:d.t,a:d.a.map(x=>!x)});
function excise(C,root,budget){
 let n=0,byRight=0;
 for(;n<budget;n++){
  const stays=specialize(neg(C),180000,C), w=commonWord(C,neg(stays));
  if(w===null){console.log(JSON.stringify({excision:{closed:true,n,byRight,states:C.t.length}}));return;}
  const u=decoder(w), blanket=fixedRightAllLeft(u.x,u.R);
  let p=commonWord(C,neg(specialize(blanket,180000,C))), T=blanket, more=true;
  if(p!==null){
   T=paddedSingleton(w);more=false;
   p=commonWord(C,neg(specialize(T,180000,C)));
  }
  if(p!==null){
   const q=run(p),v=q===null?null:decoder(q);
   A(v===null||accept(T,q));
   console.log(JSON.stringify({excision:{closed:false,n,byRight,states:C.t.length,u,parent:decoder(p),result:run(w)&&decoder(run(w))}}));
   return;
  }
  A(!accept(T,root));
  if(more)byRight++;
  C=pair(C,neg(T));
  A(accept(C,root));
 }
 console.log(JSON.stringify({excision:{closed:false,n,byRight,states:C.t.length,budget}}));
}
function confirm(z){
 const c=tape(z.input.x,z.input.L,z.input.R);
 let trace=[];
 for(let i=0;i<z.look;i++){
  const p=epis(z.input);
  for(let j=0;j<p.ticks;j++)A(transition(c));
  trace.push({x:p.x,L:p.L,R:p.R,hit:p.hit,ticks:p.ticks});
  A.deepEqual(sides(c),{x:p.x,L:p.L,R:p.R});
  if(p.hit){A(c.q===3&&!transition(c));break;}
  z.input=p;
 }
 return trace;
}
function family(){
 const r="101010111010101",fixed="101010101";
 const check=(c,q,x,L,R)=>{A.equal(c.q,q);A.deepEqual(sides(c),{x,L,R});};
 const advance=(c,n)=>{for(let i=0;i<n;i++)A(transition(c));};
 for(let n=0;n<150;n++){
  const c=tape("0",T.repeat(n),r);advance(c,31);check(c,0,"0","1"+T.repeat(n+3),P+K);
  advance(c,53);check(c,3,"0",T.repeat(n+4),fixed);
  const j=Math.floor(n/3),r2=n%3;
  const total=8*j+[117,105,103][r2];
  advance(c,total-84);
  const out=r2===0?P+K+T+K.repeat(j+1)+fixed:P+K.repeat(j+2)+fixed;
  check(c,0,"0","",out);
 }
 let mixes=0;
 for(let n=0;n<100;n++)for(const S of ["","1","10110101","00001101",K+P]){
  const m=Math.floor(n/2), H=K+T.repeat(3), c=tape("0","",P+K+T+K.repeat(n)+P+S);
  const a=n%2===0?56*m+35:56*m+89;
  advance(c,a);
  check(c,0,"0","",(P+K.repeat(2)+T.repeat(n%2?4:0)+H.repeat(m)+T+S).replace(/0+$/,""));
  mixes++;
 }
 console.log(JSON.stringify({family:{cases:150,mixes}}));
}
if(process.argv.includes("proof")){family();process.exit(0);}
const old=guardedCandidate(true,6),sep=casesAutomaton(process.argv.includes("phase"),process.argv.includes("repair")), root=encode("0","",P);
const clean=process.argv[2]==="strict"?cleanLeft(true):process.argv[2]==="left"?cleanLeft(false):null;
let C=clean?pair(pair(old,sep),clean):pair(old,sep);
if(process.argv.includes("repair"))C=sum(C,longSeam());
let u={x:"0",L:"",R:P},observed=0;
for(let i=0;i<73000;i++){
 A(!u.hit);
 if(!u.R.startsWith(THIN)){
  const w=encode(u.x,u.L,u.R);A(accept(C,w),JSON.stringify({i,u,old:accept(old,w),sep:accept(sep,w)}));observed++;
 }
 u=sweep(u.x,u.L,u.R);
}
A(accept(C,root));console.log(JSON.stringify({initial:{old:old.t.length,sep:sep.t.length,candidate:C.t.length,observed}}));
if(process.argv.includes("excise")){excise(C,root,60);process.exit(0);}
if(process.argv.includes("origins")){parentTest(C);process.exit(0);}
let d=C;
for(let k=1;k<=10;k++){
 let a,b;
 try{a=specialize({t:d.t,a:d.a.map(x=>!x)},180000,C);b=minimize(a);}
 catch(e){if(!/cap/.test(e.message))throw e;console.log(JSON.stringify({k,capped:e.message}));break;}
 const w=commonWord(d,{t:b.t,a:b.a.map(x=>!x)}), keepsRoot=accept(b,root);
 const input=w===null?null:decoder(w);
 const output=input?run(w):null;
 if(input&&output!==null){A.deepEqual(decoder(output),(({x,L,R})=>({x,L,R}))(epis(input)));}
 const trace=input?confirm({input,look:k}):null;
 if(trace){
  A.equal(trace.length,k);
  for(const z of trace.slice(0,-1))A(!z.hit&&accept(C,encode(z.x,z.L,z.R)));
  const z=trace.at(-1);A(z.hit||!accept(C,encode(z.x,z.L,z.R)));
 }
 console.log(JSON.stringify({k,states:b.t.length,raw:a.t.length,keepsRoot,w,input,trace,closed:w===null}));
 if(w===null||!keepsRoot)break;
 d=b;
}
