"use strict";
const A=require("node:assert/strict");
const W=w=>["W",w],O=w=>["O",BigInt(w)],Z=w=>["Z",BigInt(w)];
const widths=R=>R.filter(([z])=>z==="W").map(([,w])=>w);
const pack=R=>R.flatMap((w,i)=>i===0?[W(w)]:[O(2),W(w)]);
const feed=R=>[O(1),Z(1),O(1),...pack(R)];
const show=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const view=({q,l,r})=>({q,l,r});
const four=n=>4n**BigInt(n);
const budget=k=>4n*(four(k)-1n);
function sweep(V,k){
 const n=V.length;
 A(n>=2);
 return V.map((w,i)=>{
  A(w%2n===0n&&w>=2n);
  const c=k*four(i); A(i===n-1||w>=c+2n);
  return w+(i===n-1?c:-c);
 });
}
function round(s){
 A.equal(s.q,1);
 const [a,b,c,...D]=widths(s.l), R=widths(s.r), k=D.length;
 A(k>=3);A.equal(D.at(-1),2n);
 A.deepEqual(s.l,[O(3),W(a),Z(1),W(b),O(1),W(c),...D.flatMap(w=>[Z(2),W(w)]),O(2)]);
 A.deepEqual(s.r,feed(R));
 A(a>=5n&&a%2n===1n&&b>=4n&&b%2n===0n&&c>=3n&&c%2n===1n);
 A(D.every(w=>w>=2n&&w%2n===0n));
 const writes=[a-3n,b-4n,c-3n,...D.slice(0,k-3).map(w=>w-4n)];
 const after= writes.reverse().map((w,i)=>{
  const left=w-budget(i);
  A(left>=2n&&left%2n===0n);
  return left;
 }).concat(sweep(R,budget(k)));
 const [A1,B1]=[D[k-3]-1n,D[k-2]];
 A(A1>=19n&&B1>=6n);
 const V=[A1-16n,...sweep(after,60n)];
 // The already normalized long run then rotates all right widths left.
 const [m,n,o,p,...tail]=[V[0]+1n,...V.slice(1)].reverse().concat([B1-4n,2n]);
 const dt=18n*(four(R.length+k)-four(R.length))-BigInt(k)+270n*four(after.length)+14n+
   7n*BigInt(V.length);
 if(n===2n){
  A(m>=6n&&o>=2n);
  return {k,dt:dt+183n,normalized:true,s:{q:4,
    l:[O(3),W(o-1n),...[p,...tail].flatMap((w,i,a)=>i===a.length-1?[Z(2),W(w),O(2)]:[Z(2),W(w)])],
    r:pack([2n,m-2n,10n])}};
 }
 A(m>=6n&&n>=4n&&o>=2n&&p>=2n);
 return {k,dt:dt+331n,normalized:false,s:{q:1,
   l:[O(3),W(n-1n),Z(1),W(o),O(1),W(p-1n),...tail.flatMap(w=>[Z(2),W(w)]),O(2)],
   r:feed([m-4n,18n])}};
}

// Multi-round one-shot margin audit.
function starts(r,k,extra=0n){
 const q=r+k;
 const ws=Array.from({length:k},(_,i)=>192n*four(k-1-i)-2n+extra);
 const [a,b,c]=ws;
 const D=ws.slice(3).map(v=>v+4n).concat([52n+extra,14n+extra,2n]);
 const R=Array.from({length:r},(_,i)=>i===r-1?four(r)+16n*four(q)+2n+extra:(192n*four(k)-4n)*four(i)+2n+extra);
 return {q:1,l:[O(3),W(a+3n),Z(1),W(b+4n),O(1),W(c+3n),...D.flatMap(w=>[Z(2),W(w)]),O(2)],r:feed(R)};
}
function outputTuple(s){
 const [a,b,c,...D]=widths(s.l), R=widths(s.r),k=D.length;
 const ws=[a-3n,b-4n,c-3n,...D.slice(0,k-3).map(w=>w-4n)];
 const C=k=>64n*four(k)-4n;
 return [
   ...R.map((w,i)=>w+(i===R.length-1?1n:-1n)*C(k)*four(i)).reverse(),
   ...ws.map((w,i)=>w-C(k-1-i)),D[k-3]-16n,D[k-2]-4n
 ];
}
for(let r=2;r<=10;r++)for(let k=3;k<=30;k++)for(const g of [0n,2n,128n]){
 const s=starts(r,k,g),q=r+k,[m,...P]=outputTuple(s), b=P.pop(),p=P.pop();
 const a1=round(s),a2=round(a1.s),a3=round(a2.s);
 A(!a1.normalized&&!a2.normalized&&a3.normalized);
 const expect=[m-32n*four(q)-1n,...P.map((w,i)=>w-128n*four(q-2-i)),p-32n,b-8n,2n];
 A.equal(show(widths(a3.s.l)),show(expect));
 A.equal(a3.s.r[2][1],four(q+4));
 A.equal(a1.dt+a2.dt+a3.dt,6048n*four(q)-18n*four(r)+19n*BigInt(r)+18n*BigInt(k)+354n);
}
for(const locus of ["right","left-top","left-anchor","deposit","lastR"]){
 const s=starts(4,6);
 const ws=locus==="right"||locus==="lastR"?s.r:s.l;
 const i=locus==="right"?3:locus==="lastR"?s.r.length-1:locus==="left-top"?s.l.length-6:locus==="left-anchor"?s.l.length-4:1;
 ws[i][1]-=2n;
 let paid=false;
 try{const a=round(s),b=round(a.s),c=round(b.s);paid=c.normalized;}catch{}
 A(!paid,"should miss a guard with minimal "+locus);
}
console.log("756 guarded three-round packets, all exact output widths, closed clocks and five tight perturbations passed");
const L=3074958752n;
for(const j of [17,27,64,784,1380]){
 const k=j-1, Q=four(j+360),N=1024n*Q;
 const t=(i)=>L*four(i)+(192n*four(k)-4n)*four(15+i)+1n;
 for(let i=0;i<=340;i++)A(64n*four(j+17+i)+1n>=t(i+2));
 A(16n*Q+1n>=t(344));
 A(N/8n-2n>=t(345));
 A(102n*N-209n>=t(346));
}
console.log("combined gap + three-round lower bounds agree on the 341 interior rails, the older donor, and both known upper-bank payers");
