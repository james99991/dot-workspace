"use strict";
const A=require("node:assert/strict"), fs=require("node:fs"),root=__dirname;
const {step}=require(root+"/h452-frontier-big.cjs"),{skipCountOnly:skip}=require(root+"/h452-fast-counted.cjs");
const src=JSON.parse(fs.readFileSync(process.argv[2],"utf8")), L=a=>a.map(([k,v])=>[k,BigInt(v)]);
let s={q:src.s.q,l:L(src.s.l),r:L(src.s.r)},t=0n,k=0; const j=Number(process.argv[3]??27);
const jump=(a)=>skip(a)??step(a);
for(;k<298;k++){const a=jump(s); A(a);s=a;t+=a.ms??1n;}
const seed=s, time=t;
const W=x=>["W",x],O=x=>["O",x],Z=x=>["Z",x];
const rail=s.r.filter(([k])=>k==="W").map(([,v])=>v-1n);
A.deepEqual(s.l.slice(0,3),[O(3n),W(1n),Z(1n)]);
const ws=[];let p=(s.l[3][1]-3n)/2n,R=rail;
A(p>=0n);A.equal(s.l[3][1],2n*p+3n);
for(let z=0;z<j;z++){
 A.deepEqual(s.l[4+2*z],Z(1n));const u=s.l[5+2*z];
 A.equal(u[0],"W");A(u[1]>=5n&&u[1]%2n===1n);
 ws.push((u[1]-5n)/2n);
}
const T=s.l.slice(4+2*j),out=t;
const need=e=>(2n*4n**BigInt(e)-2n)/3n;
function budget(r,k){return r.length>=2&&r.every((w,i)=>w%2n===1n&&(i===r.length-1||w>=k*4n**BigInt(i)+1n))}
function sweep(k,rs){return rs.map((w,i)=>w+(i===rs.length-1?k:-k)*4n**BigInt(i))}
function feed(R){return [O(1n),Z(1n),O(1n),...R.flatMap((w,i)=>i===0?[W(w+1n)]:[O(2n),W(w+1n)])]}
const chooseResidual=(k,reserve)=>need(k)+reserve*4n**BigInt(k);
const inputs=[p,...ws], deps=inputs.map(x=>2n*x+3n);
const residualFits=(reserve)=>budget(rail,chooseResidual(j,reserve))&&
  deps.slice(0,j).every((v,a)=>v>=chooseResidual(j-1-a,reserve)+1n);
A(residualFits(42n));
A(!residualFits(43n));
console.log(JSON.stringify({exactResidual:42,terminalPayment:10}));
A(budget(R,need(j)));
const J=c=>Math.floor((((3n*c+2n)/2n).toString(2).length-1)/2);
const oo=rail.slice(0,-1).map((w,i)=>({i,at:J((w-1n)/4n**BigInt(i))}));
const dd=deps.map((v,i)=>({i,at:i+1+J(v-1n)}));
const report=(xs)=>{const a=Math.min(...xs.map(x=>x.at));return {deadline:a,rails:xs.filter(x=>x.at===a).map(x=>x.i)}};
console.log(JSON.stringify({planned:j,old:report(oo),deposits:report(dd),leftSuffix:T.slice(0,6)},(_,v)=>typeof v==="bigint"?String(v):v));
let pred=0n;
for(let z=0;z<j;z++){
 A(need(j-z-1)+1n<=2n*p+3n);
 A(budget(R,2n));
 pred+=36n*4n**BigInt(R.length-1)+5n;
 R=[2n*p+3n,...sweep(2n,R)];p=ws[z];
}
for(let z=0;z<19*j;z++){
 const a=jump(s);A(a);s=a;t+=a.ms??1n;
}
A.equal(t-out,pred);
A.equal(pred,12n*4n**BigInt(rail.length-1)*(4n**BigInt(j)-1n)+5n*BigInt(j));
A.deepEqual(R.slice(j),sweep(need(j),rail));
A.deepEqual([s.q,s.l,s.r],[1,[O(3n),W(1n),Z(1n),W(2n*p+3n),...T],feed(R)]);
console.log(JSON.stringify({extraBudget:budget(R,2n),extraIsSameShape:T[0]?.[0]==="Z"&&T[0][1]===1n&&T[1]?.[0]==="W"&&T[1][1]>=5n&&T[1][1]%2n===1n}));
A.deepEqual(R.slice(0,j),deps.slice(0,j).reverse().map((w,i)=>w-need(i)));
if(process.env.H452_SHORT_END)fs.writeFileSync(process.env.H452_SHORT_END,JSON.stringify({s,t},(_,v)=>typeof v==="bigint"?String(v):v));
console.log("Paid reserve, deposit bounds, complete packet and macro time checked for",j,"cycles;",rail.length,"→",R.length,"right words; time",String(pred));
