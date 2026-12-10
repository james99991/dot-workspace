"use strict";
// Prepared fifth repair only; no blank-reachability assertion.
const A=require("node:assert/strict"), fs=require("node:fs"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const row=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:row.s.q,l:row.s.l.map(([t,w])=>[t,BigInt(w)]),r:row.s.r.map(([t,w])=>[t,BigInt(w)])};
const L=s.l.flatMap(([t],i)=>t==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng)) s.l[L.at(-1-Number(d))][1]=BigInt(w);
const is=(r,i,t,w)=>r[i]?.[0]===t&&(w===undefined||r[i][1]===w);
const stats={tall:{accepted:0,underfunded:0,nonEven:0,exactMin:0,firstFundsFailure:null},short:{accepted:0,underfunded:0,nonEven:0,exactMin:0,firstFundsFailure:null}};
for(let j=0;j<215510;j++){
 const {q,l,r}=s, z=skip(s),y=z??step(s); A(y);
 if(q===1&&is(l,0,"O",3n)&&is(l,1,"W")&&is(r,0,"O",1n)&&
    is(r,1,"Z",1n)&&is(r,2,"O",1n)&&r.length%2===0){
   const tall=l[1][1]>=3n;
   if(tall||is(l,1,"W",1n)&&is(l,2,"Z",1n)&&is(l,3,"W")){
     const rr=r.slice(3);
     if(rr.length&&rr.every(([t,w],i)=>i%2===0?t==="W":t==="O"&&w===2n)){
       const W=rr.filter(([t])=>t==="W").map(([,w])=>w), fee=tall?4n:2n;
       const S=stats[tall?"tall":"short"];
       const valid=W.every(w=>w>=2n&&w%2n===0n);
       const R=W.map((w,i)=>(w-2n)/(4n**BigInt(i)));
       const fail=R.findIndex((v,i)=>i<R.length-1&&v<fee);
       A.equal(!!z,valid&&fail<0,"normalized guard "+j);
       if(!valid) S.nonEven++;
       else if(fail>=0){
         S.underfunded++;
         if(S.firstFundsFailure===null) S.firstFundsFailure={call:j,rail:fail,rails:W.length,reserve:String(R[fail])};
       }else{
         S.accepted++;
         if(R.some((v,i)=>i<R.length-1&&v===fee)) S.exactMin++;
         const B=y.r.filter(([t])=>t==="W").map(([,w])=>w);
         A.equal(B.length,W.length);
         for(let i=0;i<B.length;i++){
           const p=4n**BigInt(i), d=i+1===B.length?fee:-fee;
           A.equal((B[i]-2n-(i===0?1n:0n))/p,R[i]+d);
         }
       }
     }
   }
 }
 s=y;
}
console.log(JSON.stringify({calls:215510,...stats,kernelVerified:false}));
