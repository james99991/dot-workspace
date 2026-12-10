"use strict";
// Generate a proposed universal symbolic connector from a prepared tape.
// An independent Lean check verifies the schedule for all even offsets.
const A=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const row=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:row.s.q,l:row.s.l.map(([k,w])=>[k,BigInt(w)]),r:row.s.r.map(([k,w])=>[k,BigInt(w)])};
const L=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng)) s.l[L.at(-1-Number(d))][1]=BigInt(w);
const lo=42661,hi=42762;
for(let j=0;j<lo;j++)s=skip(s)??step(s);
let actual=s;
let t={q:s.q,l:s.l.map(x=>[...x]),r:s.r.map(x=>[...x])};
const ix=t.r.flatMap(([k],i)=>k==="W"?[i]:[]);
const tagged=7;
for(let i=tagged;i<ix.length;i++)t.r[ix[i]][1]+=2n*BigInt(i+1);
const mk=(s,t)=>{
 A.equal(s.q,t.q);
 const used=new Set();
 const read=k=>{
  A.equal(s[k].length,t[k].length);
  return s[k].map(([tag,v],i)=>{
    const [tt,w]=t[k][i];A(tt===tag&&w>=v&&(w-v)%2n===0n);
    const val=Number((w-v)/2n)-1;
    const tags=val<0?[]:[val];
    if(tags.length){A(tag==="W"&&val>=tagged&&val<ix.length&&!used.has(val));used.add(val);}
    return {tag,base:String(v-1n),tags};
  });
 };
 const z={mode:["mAR","mBR","mCL",null,"mEL","mFL"][s.q],left:read("l"),right:read("r")};
 A.equal(used.size,ix.length-tagged);
 return z;
};
const start=mk(s,t);
let elapsed=0n,schedule="",frames=[];
for(let j=lo;j<hi;j++){
 if(process.env.H452_PAYER_FRAMES==="1")frames.push(mk(s,t));
 const a=skip(actual), c=a?skip(s):null;
 const b=a?skip(t,c?.ms):null;
 if(a)A(b&&c&&b.ms===c.ms);
 const x=c??step(s),y=b??step(t);A(x&&y);
 actual=a??step(actual);
 s=x;t=y;elapsed+=c?.ms??1n;schedule+=a?"1":"0";
}
const stop=mk(s,t);
if(process.env.H452_PAYER_FRAMES==="1")frames.push(stop);
let common=0;
while(common<Math.min(start.left.length,stop.left.length)&&JSON.stringify(start.left.at(-1-common))===JSON.stringify(stop.left.at(-1-common))) common++;
const keep=start.left.length;
console.error(JSON.stringify({keep,common,startL:start.left.length,stopL:stop.left.length,schedule,numTagged:ix.length-tagged}));
console.log(JSON.stringify({start,stop,schedule,elapsed:String(elapsed),keep,frames}));
