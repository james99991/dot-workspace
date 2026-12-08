"use strict";
const A=require("assert/strict"), fs=require("fs");
const {step}=require("./h452-frontier-big.cjs"),{skipCountOnly:skip}=require("./h452-fast-counted.cjs");
const src=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const big=x=>({q:x.q,l:x.l.map(([k,v])=>[k,BigInt(v)]),r:x.r.map(([k,v])=>[k,BigInt(v)])});
const words=a=>a.filter(([k])=>k==="W").map(x=>x[1]);
const stages=[0,8,27,35,54,73,92,111,119,138,146,165,173,203,211,230,249,279,298];
const inp=big(src.s), m=words(inp.r).length;
const leftvars=inp.l.map(([k,w],i)=>[i,k,w]).filter(([i,k,w])=>i<80&&k==="W"&&w>=16n).map(([i])=>i);
function run(changed=[]){
 let s=big(src.s); changed.forEach(([i,k])=>s.l[i][1]+=k);
 const out=[];
 for(let j=0;j<=298;j++){
   const x=skip(s),y=x??step(s); A(y);
   if(x){const R=words(s.r);out.push({j,tall:s.l[1][1]>1n,H:R.slice(0,R.length-m),L:s.l});}
   s=y;
 }
 A.deepEqual(out.map(x=>x.j),stages);
 return out;
}
const base=run(), cols=leftvars.map(i=>run([[i,2n]]));
const paired=run(leftvars.map((i,j)=>[i,2n*BigInt(j+1)]));
const guard=new Map(),output=[];
const lin=(v,diffs,test)=>{
 const support=diffs.map((w,k)=>w===v?null:[k,w-v]).filter(Boolean);
 A(support.length<=1);
 if(!support.length){A.equal(test,v);return [null,String(v)];}
 const [[col,d]]=support;A.equal(d,2n);A.equal(test,v+2n*BigInt(col+1));
 return [leftvars[col],String(v-inp.l[leftvars[col]][1])];
};
for(const [i,row] of base.entries()){
 const C=row.tall?4n:2n;
 const deposits=row.H.map((v,j)=>lin(v,cols.map(col=>col[i].H[j]),paired[i].H[j]));
 if(i+1<base.length){
   for(const [j,[source,k]] of deposits.entries()){
     const threshold=C*4n**BigInt(j)+2n-BigInt(k);
     if(source===null){A(threshold<=0n);continue;}
     if((guard.get(source)??0n)<threshold)guard.set(source,threshold);
   }
 }else{
   const affected=row.L.slice(0,14).map(([t,v],j)=>[t,...lin(v,cols.map(col=>col[i].L[j][1]),paired[i].L[j][1])]);
   console.error(JSON.stringify({finalLeftFront:affected}));
 }
 output.push([row.j,deposits]);
}
const bound=Array.from(guard.entries()).sort((x,y)=>x[0]-y[0]).map(([j,k])=>{
 A(inp.l[j][1]>=k);return [j,String(k)];
});
console.log(JSON.stringify({bound,output}));
