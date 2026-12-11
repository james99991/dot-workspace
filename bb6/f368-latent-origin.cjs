"use strict";
const A=require("node:assert/strict");
const {specialize,commonWord,guardedCandidate,run,encode,decoder,accept,minimize,right9,ALPH}=require("./f368-outer-preimage.cjs");
const {sweep,tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const P="101",K="011101",T="01",THIN="10110";
const short="101010111010101";
const fatal="1010111010101011101010101110101010111010111010101";
const fatalParent="1010110101011101010101110101010111010111010101";
const lateFatal="10111010101011101010101110101010101010111010101";
const neg=d=>({...d,a:d.a.map(x=>!x)});
function make(start,next,end){
 const ss=[],ids=new Map(),t=[],a=[];
 function id(s){const k=JSON.stringify(s);if(!ids.has(k)){ids.set(k,ss.length);ss.push(s);}return ids.get(k);}
 id(start);
 for(let i=0;i<ss.length;i++){a.push(end(ss[i]));t.push(ALPH.map(b=>id(next(ss[i],b))));}
 return minimize({t,a});
}
function intersect(d,e){
 return make([0,0],([x,y],b)=>[d.t[x][ALPH.indexOf(b)],e.t[y][ALPH.indexOf(b)]],([x,y])=>d.a[x]&&e.a[y]);
}
function target(L,R){
 const w=encode("0",L??"",R);
 return make(0,(i,b)=>i<0?-1:i===0&&b==="0"?0:i===w.length?(L===null?b!=="#":b==="0")?i:-1:b===w[i]?i+1:-1,i=>i===w.length);
}
const right=[[1,2],[1,1],[3,1],[1,4],[3,5],[3,6],[7,1],[1,8],[3,6]];
function wideRight9(){
 return make(["R",-1,""],([s,m,h],b)=>{
  if(s==="X")return ["X"];
  if(s==="L")return [b==="#"?"X":"L"];
  if(s==="A")return [b==="#"?"X":"L"];
  if(b==="#")return m>=0&&(m&1)!==0&&h.endsWith("101")&&h!=="01101"?["A"]:["X"];
  if(m===-1&&b==="0")return ["R",-1,""];
  if(m===-1)m=(1<<4)|(1<<8);
  let u=0;
  for(let i=0;i<9;i++)if((m>>right[i][+b])&1)u|=1<<i;
  return u===0?["X"]:["R",u,(h+b).slice(-5)];
 },([s])=>s==="L");
}
// Intersection with the hypotheses of no adjacent left ones and
// at most one internal separator on the wide right. These are not
// assumed to have been proved from blank.
function countP(maxInternal, clean){
 const cap=maxInternal===null?0:maxInternal+1;
 const pats=["10","101","1011"]; // reverse A, P, W
 return make(["R",[[0,"",""]],true],([mode,buf,start],b)=>{
  if(mode==="X")return ["X"];
  if(mode==="H")return [b!=="#"?"L":"X","0"];
  if(mode==="L")return [b==="#"||clean&&buf==="1"&&b==="1"?"X":"L",b];
  if(b==="#")return [buf.some(([,p,last])=>!p&&last==="P")?"H":"X"];
  if(start&&b==="0")return ["R",buf,true];
  const set=new Map();
  function add(k,w,z){set.set(k+":"+w+":"+z,[k,w,z]);}
  for(const [k,p,last] of buf){
   const w=p+b;
   if(pats.some(v=>v.length>w.length&&v.startsWith(w)))add(k,w,"");
   const i=pats.indexOf(w);
   if(i>=0&&(i!==1||!cap||k<cap))add(k+(cap&&i===1?1:0),"","APW"[i]);
  }
  return set.size>0?["R",[...set.values()].sort(),false]:["X"];
 },([mode])=>mode==="L");
}
function advance(c,n){for(let i=0;i<n;i++)A(transition(c));return c;}
function check(c,q,x,L,R){
 A.equal(c.q,q); A.deepEqual(sides(c),{x,L,R});
}
function epis(u){
 let v=sweep(u.x,u.L,u.R),ticks=v.clock;
 while(!v.hit&&v.R.startsWith(THIN)){v=sweep(v.x,v.L,v.R);ticks+=v.clock;}
 return {x:v.x,L:v.L,R:v.R,hit:v.hit,ticks};
}
function backward(){
 const cap=120000,G=wideRight9(),D=guardedCandidate(true,6);
 const root=encode("0","",P);
 for(let i=0;i<8192;i++){
  const R=i.toString(2).padStart(13,"0").replace(/0+$/,"");
  for(const x of ["0","1"])
   A.equal(accept(G,encode(x,"0001101",R)),right9(R)&&!R.startsWith(THIN));
 }
 A(accept(G,root)); A(!accept(G,encode("0","","101101")));
 const empty={t:[[0,0,0]],a:[false]};
 const Q=intersect(G,countP(1,true)),S2=intersect(D,countP(1,true));
 let u={x:"0",L:"",R:P},wide=0;
 for(let i=0;i<73000;i++){
  if(!u.R.startsWith(THIN)){
   const w=encode(u.x,u.L,u.R);A(accept(Q,w)&&accept(S2,w));wide++;
  }
  u=sweep(u.x,u.L,u.R);A(!u.hit);
 }
 console.log(JSON.stringify({guardsCheckedOnBlankPrefix:{outer:73000,wide}}));
 for(const [guard,S] of (process.argv.includes("--separators")?[["wide-one-sep-clean",Q],["pair-cut-one-sep-clean",S2]]:[["wide-right-nine",G],["pair-cut",D]])){
  const safe=minimize(specialize(empty,cap,S));
  if(process.argv.includes("--separators")){
   const direct=commonWord(S,neg(safe));
   const one=minimize(specialize(neg(S),cap,S));
   const ex=commonWord(S,neg(one));
   A(ex!==null);
   const v=decoder(ex),r=epis(v),c=advance(tape(v.x,v.L,v.R),r.ticks);
   check(c,r.hit?3:0,r.x,r.L,r.R);
   console.log(JSON.stringify({guard,closure:false,direct:direct===null?null:decoder(direct),counterexample:v,next:r}));
  }
  for(const [tag,R,L] of [["short",short,""],["halt",fatal,""],["halt-any-left",fatal,null],["halt-parent",fatalParent,""],["late-halt",lateFatal,""]]){
   let d=target(L,R),layers=[];
   for(let depth=1;depth<=(L===null?8:20);depth++){
    let b;
    try{b=intersect(safe,neg(specialize(d,cap,safe)));}
    catch(e){if(!/cap/.test(e.message))throw e;layers.push({depth,cap});break;}
    const w=commonWord(b,b);
    let z=null,clock=null;
    if(w!==null){
     z=decoder(w);const p=epis(z);
     const o=run(w);
     A(o!==null&&!p.hit&&accept(d,o));
     A.deepEqual(decoder(o),{x:p.x,L:p.L,R:p.R});
     const c=advance(tape(z.x,z.L,z.R),p.ticks);
     check(c,0,p.x,p.L,p.R); clock=p.ticks;
    }
    const rootIn=accept(b,root);
    layers.push({depth,states:b.t.length,rootIn,parent:z,clock});d=b;
    if(w===null||rootIn)break;
   }
   const expected={
    "wide-right-nine":{"short":4,"halt":11,"halt-parent":10,"late-halt":1},
    "pair-cut":{"short":1,"halt":2,"halt-parent":1,"late-halt":1},
    "wide-one-sep-clean":{"short":2,"halt":3,"halt-any-left":3,"halt-parent":1,"late-halt":1},
    "pair-cut-one-sep-clean":{"short":1,"halt":2,"halt-any-left":2,"halt-parent":1,"late-halt":1}
   }[guard][tag];
   A(layers.every(z=>!z.rootIn));
   if(expected){
    A.equal(layers.length,expected);
    A.equal(layers.at(-1).parent,null);
   }else A(layers.at(-1).cap);
   console.log(JSON.stringify({guard,tag,layers}));
  }
 }
}
if(process.argv.includes("--backward")){backward();process.exit(0);}
for(let j=0;j<180;j++){
 const c=advance(tape("0",T.repeat(3*j),short),75);
 check(c,0,"1","1"+T.repeat(3*j+3),"1011"+T.repeat(3));
 advance(c,23+8*j);
 check(c,0,"0","",P+P+K.repeat(j+1)+P+T.repeat(3));
}
const c=advance(tape("0","",fatal),65);
const L="10100010101010001010101000101010100010101";
check(c,0,"0",L,P+K);
advance(c,44);check(c,0,"1",L,"1011"+T.repeat(3));
advance(c,33);check(c,0,"1","010101000101010100010101",P+P+K.repeat(2)+P+T.repeat(3));
advance(c,278);check(c,0,"0","1010110101","101011"+K.repeat(6));
advance(c,24);check(c,3,"1","0101","101011"+K.repeat(7));
A(!transition(c));
for(let i=0;i<256;i++){
 const U=i.toString(2).padStart(8,"0"),b=tape("0",U,fatal);
 for(let t=0;t<444;t++){A(b.head>=0);A(transition(b));}
 A(b.head>=0);
 check(b,3,"1",("0101"+U).replace(/0+$/,""),"101011"+K.repeat(7));
 A(!transition(b));
}
const p=advance(tape("0","",fatalParent),19);
check(p,0,"0","",fatal);
console.log(JSON.stringify({shortFamily:180,fatalAt:444,arbitraryLeftReplay:256,parentClock:19}));
