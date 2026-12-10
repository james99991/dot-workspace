"use strict";
// Prepared-model check. This fixture is not asserted reachable from blank.
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const src=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:src.s.q,l:src.s.l.map(([k,w])=>[k,BigInt(w)]),r:src.s.r.map(([k,w])=>[k,BigInt(w)])};
const names=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng)) s.l[names.at(-1-Number(d))][1]=BigInt(w);
let j=0, clock=0n;
const advance=want=>{
  const z=want==="literal"?null:skip(s),y=z??step(s);A(y,`stopped at ${j}`);
  if(want==="core")A(z,`core not paid at ${j}`);
  const c=z?.ms??1n;clock+=c;s=y;j++;return c;
};
const p=i=>4n**BigInt(i);
const moveTo=k=>{while(j<k)advance();A.equal(j,k);};
const out=[];
for(const [start,count,kind] of [[102512,1295,"reverse"],[111630,1294,"transfer"],[154411,1296,"reverse"],[163536,1295,"transfer"],[206350,1297,"reverse"]]){
 moveTo(start);
 const base=clock;
 let spare=null;
 for(let u=0;u<count;u++){
  const L=s.l,R=s.r,t=clock;
  if(kind==="reverse"){
    A.equal(s.q,0);
    A.deepEqual(L.slice(0,2),[["O",1n],["W",1n]]);
    const [[wx,x],[o,o2],[wy,y]]=R;A(wx==="W"&&o==="O"&&o2===2n&&wy==="W"&&x%2n===1n&&y%2n===0n);
    for(let i=0;i<7;i++)advance("literal");
    A.equal(s.q,0);
    A.deepEqual(s.l,[...L.slice(0,2),["Z",2n],["W",x+1n],...L.slice(2)]);
    A.deepEqual(s.r,[["W",y-1n],...R.slice(3)]);
    A.equal(clock-t,7n);
  }else{
    A.equal(s.q,1);
    const [[o,o2],[wa,a],[o1,o1v],[wb,b],[z,z2],[we,e]]=L;
    A(o==="O"&&o2===2n&&wa==="W"&&o1==="O"&&o1v===1n&&wb==="W"&&z==="Z"&&z2===2n&&we==="W");
    A(a>=5n&&a%2n===1n&&b>=3n&&b%2n===1n&&e>=2n&&e%2n===0n);
    const V=R.filter(([k])=>k==="W").map(([,w])=>w),n=V.length;
    const W=[a-2n,...V.map((w,i)=>w+(i+1===n?1n:-1n)*12n*p(i)-(i===0?1n:0n))];
    for(let i=0;i<33;i++)advance(i===13||i===32?"core":"literal");
    A.equal(s.q,1);A.deepEqual(s.l,[["O",2n],["W",b],["O",1n],["W",e-1n],...L.slice(6)]);
    A.deepEqual(s.r,W.flatMap((w,i)=>i===0?[["W",w]]:[["O",2n],["W",w]]));
    A.equal(clock-t,216n*p(n-1)-1n);
    if(u+1<count){
      const need=p(count-u);
      A(a-1n>=need);
      const ratio=(a-1n)/need;
      spare=spare===null||ratio<spare?ratio:spare;
    }
  }
 }
 if(kind==="transfer")A.equal(clock-base,72n*(p(count)-1n)-BigInt(count));
 out.push({kind,start,end:j,count,minDepositRatio:spare===null?null:String(spare)});
}
console.log({prepared:true,passes:out,calls:out.reduce((t,v)=>t+v.end-v.start,0)});
