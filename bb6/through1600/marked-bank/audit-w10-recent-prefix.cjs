"use strict";
// Prepared-fixture diagnostic only. Verify that only the recent digit
// inputs are needed for the exposed first-gap left prefix, even after W10.
const A=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const row=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
const s0={q:row.s.q,l:row.s.l.map(([k,w])=>[k,BigInt(w)]),r:row.s.r.map(([k,w])=>[k,BigInt(w)])};
const names=s0.l.flatMap(([k],i)=>k==="W"?[i]:[]);
const tags=Object.keys(rng).map(Number);
const pow=i=>4n**BigInt(i);
const advance=s=>{const y=skip(s)??step(s);A(y);return y;};
function run(tagged){
 let s={q:s0.q,l:s0.l.map(x=>[...x]),r:s0.r.map(x=>[...x])};
 for(const [i,d] of tags.entries())s.l[names.at(-1-d)][1]=BigInt(rng[d])+(tagged?(2n<<BigInt(i)):0n);
 for(let j=0;j<43161;j++)s=advance(s);
 const entry=s.r.filter(([k])=>k==="W").map(([,w])=>w-1n);
 const payer=entry[1136]-1n;
 const digits=Array.from({length:1136},(_,i)=>Number(payer/pow(1137-i)%4n));
 const dispatch=[7,15,41,49];
 A.equal(digits.reduce((n,m)=>n+dispatch[m],43161),86915);
 const charges=[];
 let v=0n;
 for(const m of digits){charges.push(v);v=4n*v+BigInt(m);}
 const physical=(k,w)=>[k,w+1n];
 function leftModel(k,a,z,L){
  for(let i=k;i<digits.length;i++){
   const m=digits[i],p=entry[i]-16n*charges[i];
   A(p>=19n&&p%2n===1n);
   const blocks=m===0?[["O",1n],["W",z+4n]]:m===1?[["Z",0n],["W",z+4n]]:
    [[m===2?"O":"Z",m===2?1n:0n],["W",0n],["Z",0n],["W",z+2n]];
   [a,z,L]=[(p-19n)/2n+BigInt(6-2*m),2n*a+BigInt(3-m),[...blocks,...L]];
  }
  return [["O",2n],["W",2n*a+7n],["O",1n],["W",z+4n],...L].map(([k,w])=>physical(k,w));
 }
 for(let j=43161;j<86915;j++)s=advance(s);
 const replays=[leftModel(1111,0n,0n,[]),leftModel(1111,71n,23n,[["Z",11n]])];
 for(const l of replays){
  A.deepEqual(l.slice(0,45),s.l.slice(0,45));
  let t={...s,l};
  for(let j=0;j<48;j++)t=advance(t);
  A.equal(t.l.length>=45,true);
  l.splice(0,l.length,...t.l.slice(0,45));
 }
 for(let j=0;j<48;j++)s=advance(s);
 for(const l of replays)A.deepEqual(l,s.l.slice(0,45));
 const deep=s.r.slice(4);
 A.equal(deep.length,294);
 for(let j=0;j<147;j++){
  A.equal(deep[2*j][0],"O"); A.equal(deep[2*j][1],2n);
  const [k,w]=deep[2*j+1];A.equal(k,"W");A.equal(w%2n,0n);
  if(j<146)A(w>=2n+315529120n*pow(j));
 }
 return {left:s.l.slice(0,45),right:s.r.slice(0,4)};
}
const b=run(false),t=run(true);
A.deepEqual(b.right,t.right);
const differences=b.left.flatMap(([k,v],i)=>{const [m,w]=t.left[i];A.equal(k,m);return v===w?[]:[[i,(w-v).toString()]];});
A.deepEqual(differences,[[1,"65536"]]);
console.log({prepared:true,firstInputRail:1111,lastInputRail:1135,leftTokens:45,
 arbitraryLeftSeeds:2,deepWidths:147,fee:315529120,leftDifferences:differences});
