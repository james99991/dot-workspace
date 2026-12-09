"use strict";
// Derive candidate boundaries; this code is not an authoritative proof.
const fs=require("node:fs"),path=require("node:path"),A=require("node:assert/strict");
const dir=process.argv[3], span=Number(process.env.H452_SHARD_CALLS??48000);
A(Number.isSafeInteger(span)&&span>0);
const shards=[]; const arcs=[]; let stage=0;
if(dir)fs.mkdirSync(dir,{recursive:true});
const {step}=require("../h452-frontier-big.cjs"),{skipCountOnly:skip}=require("../h452-fast-counted.cjs");
const ser=s=>JSON.stringify(s,(_,v)=>typeof v==="bigint"?String(v):v);
const strip=a=>a.map(([k,v])=>[k,BigInt(v)]);
const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8").trim().split("\n").at(-1));
let s={q:seed.s.q,l:strip(seed.s.l),r:strip(seed.s.r)},t=BigInt(seed.i);
const widths=s=>s.l.filter(([k])=>k==="W").map(([,v])=>v);
const frame=(w,N)=>({q:4,l:[["O",3n],["W",w[0]],...w.slice(1).flatMap(v=>[["Z",2n],["W",v]]),["O",2n]],
  r:[["W",2n],["O",2n],["W",N],["O",2n],["W",10n]]});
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
function ordinary(count){
 A(donor(s));
 const arc=[edge()];
 let w=widths(s),N=s.r[2][1];
 for(let k=0;k<count;k++){
  A.equal(N,4n**BigInt(w.length+1)); A.equal(w.at(-1),2n);
  const charge=N/4n+(1039n*N/8n-775823n)/3n;
  A(w[0]%2n===1n&&w[0]>=charge);
  for(let i=1;i+1<w.length;i++)A(w[i]%2n===0n&&w[i]>=56n*4n**BigInt(w.length-2-i)+2n);
  t+=29988n*N+84n*BigInt(w.length)+137250930n;
  w=[2303n*N/2n+4824759n,w[0]+2n-charge,...w.slice(1,-1).map((v,i)=>v-56n*4n**BigInt(w.length-3-i)),2n];
  N*=4n;
  if((k+1)%24===0||k+1===count)arc.push({i:t,s:frame(w,N),moves:k+1});
 }
 s=frame(w,N);emit();
 arcs.push(arc);
}
A.equal(s.r[2][1],2n**1644n);emit();
exact(1600);ordinary(281);
exact(2166);ordinary(1);
exact(2172);ordinary(63);
if(dir){
 A(shards.length>0&&shards.length<=256);
 fs.writeFileSync(path.join(dir,"plan.json"),JSON.stringify({include:shards}));
 arcs.forEach((xs,i)=>fs.writeFileSync(path.join(dir,`ordinary${i}.jsonl`),xs.map(ser).join("\n")+"\n"));
}
