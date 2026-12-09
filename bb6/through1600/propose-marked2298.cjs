"use strict";
// Derive candidate boundaries; this code is not an authoritative proof.
const fs=require("node:fs"),path=require("node:path"),A=require("node:assert/strict");
const dir=process.argv[3], span=Number(process.env.H452_SHARD_CALLS??48000);
A(Number.isSafeInteger(span)&&span>0);
const shards=[]; let stage=3;
if(dir)fs.mkdirSync(dir,{recursive:true});
const {step}=require("../h452-frontier-big.cjs"),{skipCountOnly:skip}=require("../h452-fast-counted.cjs");
const ser=s=>JSON.stringify(s,(_,v)=>typeof v==="bigint"?String(v):v);
const strip=a=>a.map(([k,v])=>[k,BigInt(v)]);
const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8").trim().split("\n").at(-1));
let s={q:seed.s.q,l:strip(seed.s.l),r:strip(seed.s.r)},t=BigInt(seed.i);

function donor({q,l,r}){
 if(q!==4||r.length!==5||r[0][0]!=="W"||r[0][1]!==2n||r[1][0]!=="O"||r[1][1]!==2n||
    r[2][0]!=="W"||r[3][0]!=="O"||r[3][1]!==2n||r[4][0]!=="W"||r[4][1]!==10n||
    l.length<5||l.length%2!==1||l[0][0]!=="O"||l[0][1]!==3n||l[1][0]!=="W"||l[1][1]<3n||
    l.at(-1)[0]!=="O"||l.at(-1)[1]!==2n||l.at(-2)[1]!==2n)return false;
 return l.slice(2,-1).every(([tag,v],i)=>
     i%2===0?tag==="Z"&&v===2n:tag==="W"&&v>=2n&&v%2n===0n);
}
function emit(){A(donor(s));console.log(ser({i:t,s}));}
function edge(){return {i:t,s};}
function exact(bits){
 let input=edge(), part=0;
 function save(){
  if(!dir)return;
  const id=`E${stage}P${part++}`;
  fs.writeFileSync(path.join(dir,id+".jsonl"),ser(input)+"\n"+ser(edge())+"\n");
  shards.push({id,stage,part:part-1});
  input=edge();
 }
 for(let k=0;k<4000000;k++){
  const g=skip(s),x=g??step(s); A(x);
  t+=g?g.ms:1n;s={q:x.q,l:x.l,r:x.r};
  if(donor(s)){A.equal(s.r[2][1],2n**BigInt(bits));save();stage++;emit();return;}
  if((k+1)%span===0)save();
 }
 A.fail("no proposed exceptional boundary in call budget");
}
A.equal(s.r[2][1],2n**2298n); emit();
exact(2300);
if(dir) fs.writeFileSync(path.join(dir,"plan.json"),JSON.stringify({include:shards}));
