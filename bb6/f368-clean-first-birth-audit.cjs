"use strict";
const A=require("node:assert/strict");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const {encode,accept,minimize,commonWord,specialize}=require("./f368-outer-preimage.cjs");
const {nfa,determinize,product,complement}=require("./f368-regular-quotient.cjs");
const {graph}=require("./f368-fatal-product-graph.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const {auditOne}=require("./f368-first-exit-audit.cjs");
const allowed=graph().allow,cap=30000, alphabet="01#";
const and=(a,b)=>minimize(product(a,b,(a,b)=>a&&b));
const adj={t:[[0,0,1],[2,2,5],[2,3,5],[2,4,5],[4,4,5],[5,5,5]],a:[false,false,false,false,true,false]};
const halt=minimize(specialize({t:[[0,0,0]],a:[false]},cap));
const pure=and(and(allowed,complement(adj)),complement(halt));
const born=exactPre(and(allowed,adj),pure,cap).dfa;

// Independent inverse of the right pair scan. The only scanner
// observation is whether we have exited just before the last
// deposited bit. There is no model-output preimage in this code.
function read(s,b) {
 if(s==="hit"||s==="exit")return s;
 if(s==="zo")return b?"hit":"sp";
 const part=s.slice(0,-1), m=s.at(-1), add=m==="p"?"q":"s";
 if(part==="s")return (b?"o":"z")+m;
 if(part==="z")return b?"zo":"zz"+m;
 if(part==="o")return !b?"oz"+m:m==="s"?"zzp":"exit";
 if(part==="zz")return m!=="p"?"exit":b?"zp":"op";
 if(part==="oz")return "s"+add;
 throw Error(s);
}
function earlyGuard(){
 const n=nfa(cap),map=new Map(),rows=[];
 function id(q){
  const k=JSON.stringify(q);
  if(!map.has(k)){map.set(k,n.id());rows.push(q);}
  return map.get(k);
 }
 function step(q,b){
  const [mode,k,last,s]=q;
  if(mode==="far") return b==="#"?[]:b==="0"?[q,["v",0,"", "sq"]]:[q];
  if(mode==="v"){
   if(b==="#")return k===2&&last==="0"?[["head",0,"",s]]:[];
   const nxt=k?read(read(s,false),b==="0"):s;
   return [["start",Math.min(k+1,2),b,nxt]];
  }
  if(mode==="start") return b==="1"?[["v",k,last,s]]:[];
  if(mode==="head")return b==="0"&&read(s,false)==="exit"?[["old"]]:[];
  if(mode==="old")return b==="1"?[["done"]]:[];
  if(mode==="done")return b==="#"?[]:[q];
  throw Error(mode);
 }
 let roots=[["far"]];
 for(let i=0;i<2;i++)roots=roots.flatMap(q=>step(q,"0"));
 const starts=roots.map(id);
 for(const [i,q] of rows.entries()){
  n.a[i]=q[0]==="done";
  for(let b=0;b<3;b++)n.t[i][b]=step(q,alphabet[b]).map(id);
 }
 return minimize(determinize(n,starts,cap));
}
const guard=earlyGuard(), analytic=and(guard,pure);
A.equal(commonWord(born,complement(analytic)),null);
A.equal(commonWord(analytic,complement(born)),null);
const sample={x:"0",L:"1",R:"101010111010101"}, w=encode(sample.x,sample.L,sample.R);
A(accept(pure,w));A(accept(born,w));
const p=tape(sample.x,sample.L,sample.R);
for(let j=0;j<31;j++)A(transition(p));
A.equal(p.q,0);A.deepEqual(sides(p),{x:"0",L:"10101011",R:"101011101"});
for(let j=31;j<95;j++)A(transition(p));
A.equal(p.q,3);A.equal(sides(p).x,"1");A(!transition(p));
const cyl=nfa(cap),s=cyl.id(),e=cyl.id();cyl.edge(s,w,e);cyl.a[e]=true;
for(const b of ["0","1"])cyl.edge(e,b,e);
const ray=and(pure,minimize(determinize(cyl,[s],cap))), P=exactPre(ray,pure,cap);
A(!P.dfa.a.some(Boolean));
let tests=0, births=0;
for(let r=1;r<131072;r++)for(const x of ["0","1"])for(const L of ["","1","101","10001","010101"]){
 const R=r.toString(2).replace(/0+$/,""),word=encode(x,L,R);
 if(!accept(pure,word))continue;
 const actual=auditOne({x,L,R},true).p;A(!actual.hit);
 A.equal(actual.L.includes("11"),accept(guard,word));
 tests++; if(actual.L.includes("11"))births++;
}
console.log(JSON.stringify({cleanProtectedStates:pure.t.length,rawEarlyExitGuardStates:guard.t.length,dirtyBirthStates:born.t.length,
  classifiersEqual:true,literalTests:tests,births,preparedFirstReturn:31,preparedHaltAfterDefinedMoves:95,
  preparedCylinderHasNoCleanPredecessor:true,blankVerdict:false}));
