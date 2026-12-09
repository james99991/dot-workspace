"use strict";
const A=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const repo=path.resolve(process.argv[2]);
const {step}=require(path.join(repo,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(repo,"h452-fast-counted.cjs"));
const ds=fs.readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse);
const low=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
const strs=Object.entries(low).map(([d,w])=>[Number(d),BigInt(w)]);
const adapt=s=>({q:s.q,l:s.l.map(([k,v])=>[k,BigInt(v)]),r:s.r.map(([k,v])=>[k,BigInt(v)])});
const widths=s=>s.l.filter(([k])=>k==="W").map(([,v])=>v);
const src=ds[1], end=ds[2];
const want=widths(adapt(end.s));
const donor=({q,l,r})=>q===4&&r.length===5&&r[0][0]==="W"&&r[0][1]===2n&&r[1][0]==="O"&&r[1][1]===2n&&
    r[2][0]==="W"&&r[3][0]==="O"&&r[3][1]===2n&&r[4][0]==="W"&&r[4][1]===10n&&
    l.length>=5&&l.length%2===1&&l[0][0]==="O"&&l[0][1]===3n&&l[1][0]==="W"&&l[1][1]>=3n&&
    l.at(-1)[0]==="O"&&l.at(-1)[1]===2n&&l.at(-2)[1]===2n&&
    l.slice(2,-1).every(([k,v],i)=>i%2===0?k==="Z"&&v===2n:k==="W"&&v%2n===0n&&v>=2n);
for(const label of (process.env.H452_SLIP_CASES??"baseline,minus2,plus2,guard-floor,plus-unit,plus-tenth").split(",")){
 let s=adapt(src.s),t=BigInt(src.i),k=0;
 const inWidths=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
 const dMap=new Map();
 for(const [d,lo] of strs){
   const i=inWidths.at(-d-1),old=s.l[i][1];
   const nw=label==="baseline"?old:label==="minus2"?old-2n:label==="plus2"?old+2n:
     label==="guard-floor"?lo:label==="plus-unit"?old+4n**BigInt(d):old+2n*(old/20n);
   A(nw%2n===0n&&nw>=2n);s.l[i][1]=nw;dMap.set(d,nw-old);
 }
 for(;k<2000000;k++){
   const g=skip(s),y=g??step(s);if(!y)break;
   s={q:y.q,l:y.l,r:y.r};t+=g?g.ms:1n;
   if(donor(s)){
      const out=widths(s);
      const full=out.length===want.length;
      const active=full?out.flatMap((w,i)=>w===want[i]?[]:[out.length-1-i]):null;
      const ratio=(n,d)=>d!==0n&&n%d===0n&&n/d<100&&n/d> -100?String(n/d):null;
      const slopes=full?active.map(d=>[d,ratio(out.at(-1-d)-want.at(-1-d),dMap.get(d)??0n)]):null;
      const headSlope=full?ratio(out.at(-1-1147)-want.at(-1-1147),dMap.get(1148)??0n):null;
      console.log(JSON.stringify({label,calls:k+1,scale:s.r[2][1].toString(2).length-1,n:out.length,clockExact:t===BigInt(end.i),changed:active?.length,first:active?.slice(0,30),slopes,headSlope,pureTransport:full&&out.every((w,i)=>{const d=out.length-1-i;return w-want[i]===(d===1148?0n:(dMap.get(d===1147?1148:d)??0n));})}));
      break;
   }
 }
}
