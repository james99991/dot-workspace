"use strict";
// Arithmetic regression on the prepared canonical input exported by
// audit-fifth-canonical-transfer.cjs with H452_CANONICAL_JSON=1.
// It neither roots the prepared input nor assumes all future shifts.
const A=require("node:assert/strict"), fs=require("node:fs");
const f=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
let [a,b,c,d,p]=["a","b","c","d","p"].map(k=>BigInt(f[k]));
const W=f.W.map(BigInt), R=[2n*p+13n,...f.R.map(BigInt)];
const pow=i=>4n**BigInt(i);
const reserve=k=>4n*pow(k)-4n;
const J=reserve(W.length), fixed=732n, markOld=2, mark=1136;
const writes=[];
for(let i=0;i<W.length;i++) {
 const k=W.length-1-i;
 A(a>=6n&&b>=1n&&d>=1n&&reserve(k)+fixed*pow(k)<=2n*a);
 writes.push(2n*a+1n);
 [a,b,c,d]=[b-1n,c,d-1n,W[i]];
}
const V=writes.reverse().map((w,i)=>w-reserve(i)).concat(
 R.map((w,i)=>w+(i===R.length-1?1n:-1n)*J*pow(i)));
const tail=V.slice(7), q=[];
for(let i=0;i<tail.length-1;i++) {
 A(tail[i]%2n===1n);
 q.push((tail[i]-1n)/pow(i));
}
const low=q.reduce((u,v)=>u<v?u:v);
A.equal(q[mark],low); A(q.every((v,i)=>i===mark||v>low));
const runner=q.filter((_,i)=>i!==mark).reduce((u,v)=>u<v?u:v);
const floor=fixed*pow(7), fee=3604480n;
A.equal(floor-fee,16n*(low-fee+1n)); A(runner>=floor);
const patch=(fixed-251n)*pow(1143);
const patched=[...R];patched[markOld]+=patch;
A(patched.every((v,i)=>v%2n===1n&&(i===patched.length-1||
 v>=(J+fixed*pow(W.length))*pow(i)+1n)));
console.log({payer:mark, low:String(low), runner:String(runner), requiredOtherFloor:String(floor),
 marginAfterCommonFee:String(runner-fee-16n*(low-fee+1n)), patchFactor:String(fixed-251n),
 departedLeftWords:W.length});

// Independent randomized exercise of the sufficient inequality, plus a
// sharp witness when the inequality is weakened by one unit.
let rng=0x5eed1234;
function draw(k) { rng=(Math.imul(rng,1664525)+1013904223)|0; return (rng>>>0)%k; }
for(let i=0;i<100000;i++) {
  const e=draw(7),s=draw(5),u=pow(draw(4)),V=pow(e+draw(5));
  const dv=e-draw(s+1);
  const v=dv>=0?V/pow(dv):V*pow(-dv);
  const U=u*pow(e), q=BigInt(draw(256)), m=BigInt(draw(Number(q+1n))), n=BigInt(draw(256));
  const g=n+pow(s)*(q-m+1n)+BigInt(draw(10));
  const x=q*U+BigInt(draw(Number(U)));
  const y=g*V+BigInt(draw(Number(V)));
  A(pow(e)*v<=pow(s)*V);
  A((x-m*U)/u < (y-n*V)/v);
}
for(let s=0;s<8;s++) {
  const e=3,u=1n,U=pow(e),V=pow(e),v=pow(s);
  const q=43n,m=13n,n=6n,g=n+pow(s)*(q-m+1n)-1n;
  A.equal((q*U+(U-1n)-m*U)/u,(g*V+(V-1n)-n*V)/v);
}
console.log({asymmetricCases:100000,exactMarginCounterexamples:8});
