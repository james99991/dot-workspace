"use strict";
const a=require("node:assert/strict"), fs=require("node:fs"), crypto=require("node:crypto");
const {skip,skipCountOnly}=require("./h452-fast-counted.cjs"),{step,start}=require("./h452-frontier-big.cjs");
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const conf=s=>({q:s.q,l:s.l,r:s.r});
const sig=s=>crypto.createHash("sha256").update(ser(conf(s))).digest("hex");
function run(seed,proposed,limit){
 const now=performance.now(),g=proposed?skipCountOnly:skip;
 let s=seed,t=0n,hits=0;
 for(let k=0;k<limit;k++){
  const j=g(s),n=j??step(s);a(n);
  if(j){hits++;a.equal(typeof j.k,proposed?"object":"bigint");if(proposed)a.equal(j.k,null);}
  s=n;t+=j?j.ms:1n;
 }
 return {info:{t,hash:sig(s),hits},elapsed:performance.now()-now};
}
function pair(seed,limit,mode){
 const slow=run(seed,false,limit), fast=run(seed,true,limit);
 a.deepEqual(slow.info,fast.info);
 console.log(ser({mode,calls:limit,...fast.info,withWeightsMs:Math.round(slow.elapsed),
   countOnlyMs:Math.round(fast.elapsed)}));
}
pair(start(),50000,"blank");
if(process.argv[2]){
 const s=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).s,
  b=xs=>xs.map(([t,v])=>[t,BigInt(v)]);
 pair({q:s.q,l:b(s.l),r:b(s.r)},Number(process.argv[3]??10000),"prepared checkpoint");
}
const rail=(x,n)=>Array.from({length:n},(_,i)=>i? [["O",2n],["W",x]]:[["W",x]]).flat();
const s={q:1,l:[["O",3n],["W",3n]],r:[["O",1n],["Z",1n],["O",1n],...rail(1n<<10000n,4600)]};
const check=(g)=>{
  let w,t=performance.now();
  for(let i=0;i<100;i++)w=g(s);
  a(w);
  return [w,performance.now()-t];
};
const [w,t]=check(skip),[v,u]=check(skipCountOnly);
a.equal(typeof w.k,"bigint");a.equal(v.k,null);
a.deepEqual({...w,k:null},v);
console.log(ser({mode:"4600-rail stress",calls:100,hash:sig(v),withWeightsMs:Math.round(t),countOnlyMs:Math.round(u)}));
