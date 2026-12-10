"use strict";
// Prepared data only. Track additive lineage by a paired replay.
const A=require("node:assert/strict"), fs=require("node:fs"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const row=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
const read=()=>({q:row.s.q,l:row.s.l.map(([t,w])=>[t,BigInt(w)]),r:row.s.r.map(([t,w])=>[t,BigInt(w)])});
let s=read(),t=read();
const L=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
const ds=process.argv.slice(5).map(Number);
A(ds.length&&new Set(ds).size===ds.length);
for(const [d,w] of Object.entries(rng)) s.l[L.at(-1-Number(d))][1]=t.l[L.at(-1-Number(d))][1]=BigInt(w);
for(let i=0;i<ds.length;i++) t.l[L.at(-1-ds[i])][1]+=2n<<BigInt(i);
const kinds=x=>!x?"literal":x.ffour?"ffour":x.along?"along":x.aodd?"aodd":x.apacket?"apacket":"B";
const sample=new Set([0,42761,42762,42763,42769,42770,42777,42778,42796,42797,42800]);
let last=[],moves=[],cuts=new Map(),route=[],elapsed=0n;
function mark(call,show=true) {
 const out=[];
 for(const a of ["l","r"]){
   let wIx=-1;
   for(let j=0;j<s[a].length;j++){
     const [k,v]=s[a][j],[kk,vv]=t[a][j];
     A.equal(k,kk);
     if(k==="W")wIx++;
     if(v===vv)continue;
     const b=(vv-v)/2n;
     A(k==="W"&&vv>v&&(vv-v)%2n===0n&&b<(1n<<BigInt(ds.length)));
     const ids=ds.filter((_,k)=>(b>>BigInt(k))&1n);
     if(show)out.push({a,j,wIx,ids,q:wIx<0?null:String((v-2n)/(4n**BigInt(wIx)))});
   }
 }
 A.equal(out.flatMap(x=>x.ids).length,ds.length);
 const location=out.map(x=>[x.a,x.wIx,x.ids]);
 if(JSON.stringify(location)!==JSON.stringify(last))moves.push({call,mode:s.q,location});
 if(sample.has(call))cuts.set(call,{elapsed,W:s.r.flatMap(([k,v])=>k==="W"?[v]:[]),payer:out.find(x=>x.ids.includes(1147))});
 if(sample.has(call))console.log(JSON.stringify({call,mode:s.q,rail1145:s.r.filter(x=>x[0]==="W")[1145]?String((s.r.filter(x=>x[0]==="W")[1145][1]-2n)/4n**1145n):null,marks:out}));
 last=location;
}
for(let j=0;j<=42800;j++){
 if(j>=42750||j===0||j%250===0)mark(j);
 const a=skip(s),b=skip(t);
 const y=a??step(s),z=b??step(t);
 A(y&&z&&y.q===z.q&&y.l.length===z.l.length&&y.r.length===z.r.length,"shape "+j);
 A(kinds(a)===kinds(b)&&(a?.ms??1n)===(b?.ms??1n),"clock "+j);
 if(j>=42762&&j<42796)route.push({call:j,mode:s.q,type:kinds(a),clock:String(a?.ms??1n)});
 elapsed+=a?.ms??1n; s=y;t=z;
}
const E=cuts.get(42762),F=cuts.get(42796);
A.equal(E.W.length,F.W.length);
const p=4n**1145n,w0=E.W[1145],w1=F.W[1145];
const intermediate=[42762,42763,42769,42770,42777,42778,42796].map(call=>{
 const a=cuts.get(call), index=a.payer.wIx, w=a.W[index], delta=w-w0;
 return {call,index,q:a.payer.q,deltaWhole:String(delta/p),zeroRemainder:delta%p===0n};
});
const all={};
for(let i=0;i<E.W.length;i++){
 const a=E.W[i]-F.W[i],b=4n**BigInt(i);
 const cat=i===E.W.length-1?"final":a===2n*b?"debit2":a===0n?"equal":"other";
 all[cat]=(all[cat]??0)+1;
}
console.log(JSON.stringify({elapsed:String(F.elapsed-E.elapsed),route,intermediate,exactPayerDebit2:w0-w1===2n*p,equalRemainder:(w0-2n)%p===(w1-2n)%p,deltaKinds:all}));
console.log(JSON.stringify({sampledLocationChanges:moves.length,finalChanges:moves.slice(-24),kernelVerified:false}));
