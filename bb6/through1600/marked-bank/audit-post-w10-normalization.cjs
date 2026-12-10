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
const junctions=[
 [86963,102512,365,null],
 [111577,111630,1,[52]],
 [154332,154411,3,[10,40,48]],
 [163483,163536,1,[52]],
 [206271,206350,3,[10,40,48]],
 [215429,215482,1,[52]],
 [215482,215510,1,[13]]
].map(([a,b,count,at])=>({a,b,count,at,got:[],before:null,bits:0}));
const bank=ws=>ws.flatMap((w,i)=>i===0?[["W",w]]:[["O",2n],["W",w]]);
const return79=(L,R)=>{
 const a=L[1][1],V=R.map(([k,w])=>k==="W"?w:null).filter(w=>w!==null),n=V.length;
 A.deepEqual(L,[["O",2n],["W",a],["O",1n],["W",1n],["O",2n]]);
 A.deepEqual(R,bank(V));
 A(a>=7n&&a%2n===1n&&V[0]>=15n&&V[0]%2n===1n&&n>=2);
 for(let i=1;i<n;i++)A(V[i]%2n===0n&&V[i]>=(i+1===n?2n:2n+12n*p(i)));
 const F=V.map((w,i)=>i===0?w-13n:i+1===n?w+12n*p(i):w-12n*p(i));
 return {q:0,l:[["O",1n],["W",1n],["O",2n]],r:bank([1n,a-3n,...F]),ms:54n*p(n)+19n};
};
const join53=(L,R)=>{
 const a=L[3][1],b=R[0][1];
 A.deepEqual(L.slice(0,4),[["O",1n],["W",1n],["Z",2n],["W",a]]);
 A.deepEqual(R,[["W",b]]);
 A(a>=2n&&a%2n===0n&&b>=5n&&b%2n===1n);
 return {q:1,l:[["O",2n],["W",b],["O",1n],["W",a-1n],...L.slice(4)],r:[["W",7n]],ms:105n};
};
const stamp=s=>[s.q,s.l.length,s.r.length];
const moveTo=k=>{
 while(j<k){
  const i=j,g=junctions.find(g=>g.a<=i&&i<g.b), t=clock;
  if(g&&g.a===i){
   g.before=stamp(s);g.t=t;
   if(g.b-g.a===79)g.pred=return79(s.l,s.r);
   if(g.b-g.a===53)g.pred=join53(s.l,s.r);
  }
  const c=advance();
  if(g&&c!==1n)g.got.push(i-g.a);
  if(g&&g.b===j){
   g.after=stamp(s);
   if(g.pred){
    A.equal(s.q,g.pred.q);A.deepEqual(s.l,g.pred.l);A.deepEqual(s.r,g.pred.r);
    A.equal(clock-g.t,g.pred.ms);delete g.pred;
   }
   g.bits=(clock-g.t).toString(2).length;
   if(g.bits<128)g.clock=String(clock-g.t);
   delete g.t;
  }
 }
 A.equal(j,k);
};
const out=[];
for(const [start,count,kind] of [[102512,1295,"reverse"],[111630,1294,"transfer"],[154411,1296,"reverse"],[163536,1295,"transfer"],[206350,1297,"reverse"]]){
 moveTo(start);
 const base=clock;
 let spare=null;
 if(kind==="transfer")A.equal(s.r.filter(([k])=>k==="W").length,1);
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
    // This is the Lean one-shot guard: stored a = (physical a-5)/2.
    const storedA=(a-5n)/2n, remaining=count-u-1;
    A(p(remaining+1)<=2n*storedA+4n);
    if(remaining>0){
      const need=p(remaining+1);
      const ratio=(a-1n)/need;
      spare=spare===null||ratio<spare?ratio:spare;
    }
  }
 }
 if(kind==="transfer")A.equal(clock-base,72n*(p(count)-1n)-BigInt(count));
 out.push({kind,start,end:j,count,minDepositRatio:spare===null?null:String(spare),freshDepositGuards:kind==="transfer"?count:0});
}
moveTo(215510);
for(const g of junctions){
 A.equal(g.got.length,g.count,JSON.stringify([g.a,g.b]));
 if(g.at!==null)A.deepEqual(g.got,g.at);
}
// Cross-check the repeated 79-dispatch connector away from both measured
// banks, including its smallest prepaid head and rail widths.
let synthetic79=0;
for(let n=2;n<=36;n++)for(const a of [7n,9n,41n,4097n])for(const pad of [0n,2n,6n,40n]){
 const V=[15n+pad,...Array.from({length:n-2},(_,i)=>2n+pad+12n*p(i+1)),2n+pad];
 const input=bank(V);
 let x={q:1,l:[["O",2n],["W",a],["O",1n],["W",1n],["O",2n]],r:input},t=0n;
 for(let i=0;i<79;i++){
  const z=skip(x);
  A.equal(!!z,[10,40,48].includes(i),JSON.stringify([n,i]));
  t+=z?.ms??1n;x=z??step(x);A(x);
 }
 A.equal(x.q,0);
 A.deepEqual(x.l,[["O",1n],["W",1n],["O",2n]]);
 const F=return79([["O",2n],["W",a],["O",1n],["W",1n],["O",2n]],input);
 A.deepEqual(x.r,F.r);
 A.equal(t,F.ms);
 synthetic79++;
}
console.log({prepared:true,synthetic79,passes:out,calls:out.reduce((t,v)=>t+v.end-v.start,0),
 junctions:junctions.map(({a,b,count,at,before,after,bits,clock})=>({a,b,count,at,before,after,bits,clock}))});
