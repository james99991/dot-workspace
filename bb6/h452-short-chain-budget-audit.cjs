"use strict";
// Standalone arithmetic check; run with Node.
const print=x=>console.log(JSON.stringify(x));
// H452 short-chain arithmetic. Checks exactness against the literal list recurrence;
// uses no assumptions about the machine reaching the input shape.
const P=j=>4n**BigInt(j), A=j=>(2n*P(j)-2n)/3n;
const isOdd=x=>x%2n===1n, ok=(R,k)=>R.length>=2&&R.every((x,i)=>isOdd(x)&&(i===R.length-1||x>=k*P(i)+1n));
const sw=(k,R)=>R.map((x,i)=>x+(i===R.length-1?k:-k)*P(i));
const literal=(R,ds)=>{
 let n=0;
 for(;n<ds.length;n++){
  if(!ok(R,2n))return {n,R};
  R=[ds[n],...sw(2n,R)];
 }
 return {n,R};
};
function reserveToSteps(c){
 if(c<0n)return -1;
 const q=(3n*c+2n)/2n;
 return Math.floor((q.toString(2).length-1)/2);
}
function exact(R,ds,steps=ds.length){
 if(steps===0)return {n:0,R};
 if(R.length<2||R.some(x=>!isOdd(x)))return {n:0,R};
 let n=steps;
 for(let i=0;i<R.length-1;i++)n=Math.min(n,Math.max(0,reserveToSteps((R[i]-1n)/P(i))));
 for(let a=0;a<n;a++){
  if(!isOdd(ds[a]))n=Math.min(n,a+1);
  else n=Math.min(n,a+1+Math.max(0,reserveToSteps(ds[a]-1n)));
 }
 return {n,R:[...Array.from({length:n},(_,i)=>ds[n-1-i]-A(i)),...sw(A(n),R)]};
}
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const cmp=(R,D)=>{
 const a=literal(R,D),b=exact(R,D);
 if(ser(a)!==ser(b))throw Error(ser([R,D,a,b]));
};
let seed=20261208n;
const rng=n=>{seed=(1103515245n*seed+12345n)%2147483648n;return seed%BigInt(n)};
const odd=n=>2n*rng(n)+1n;
for(let trial=0;trial<10000;trial++){
 const z=2+Number(rng(15)),m=1+Number(rng(40)),i=Number(rng(z-1)),j=Number(rng(m)),cap=Number(rng(m+4));
 const R=Array.from({length:z},(_,k)=>A(m)*P(k)+odd(16));
 const ds=Array.from({length:m},(_,a)=>A(m-a-1)+odd(16));
 if(trial%4===0)R[i]=A(cap)*P(i)+odd(16);
 if(trial%4===1)ds[j]=A(cap)+odd(16);
 if(trial%4===2){if(j%2)R[i]++; else ds[j]++;}
 cmp(R,ds);
}
print({trials:10000});

