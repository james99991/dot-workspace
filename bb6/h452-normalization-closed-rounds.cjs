"use strict";

// Three guarded transfers computed directly on the width vectors, with
// no counted-machine steps after the first tall/short entrance. Compare
// with a separately saved counted donor and exact macro clock.
const A=require("node:assert/strict"),fs=require("node:fs");
const {step}=require("./h452-frontier-big.cjs"),{skipCountOnly:skip}=require("./h452-fast-counted.cjs");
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
function check(start,frozen){
 const x=JSON.parse(fs.readFileSync(start,"utf8")),v=x.s??x;
 const conv=S=>S.map(([z,w])=>[z,BigInt(w)]);
 let s={q:v.q,l:conv(v.l),r:conv(v.r)}, t=0n;
 for(let i=0;i<34227;i++){const j=skip(s);s=j??step(s);A(s);t+=j?.ms??1n;}
 const k=[];
 for(let i=0;i<3;i++){const z=round(s);k.push(z.k);A.equal(z.normalized,i===2);t+=z.dt;s=z.s;}
 const f=JSON.parse(fs.readFileSync(frozen,"utf8"));
 A.deepEqual(s,{q:f.s.q,l:conv(f.s.l),r:conv(f.s.r)});
 A.equal(t,BigInt(f.t));
 A(s.r[2][1]===four(widths(s.l).length+1));
 console.log(start,"closed return matches the entire counted donor and clock",show({k,exponent:s.r[2][1].toString(2).length-1}));
}
A(process.argv.length>=4&&process.argv.length%2===0,"pass pairs: predonor.json counted-normalized-donor.json");
for(let i=2;i<process.argv.length;i+=2)check(process.argv[i],process.argv[i+1]);
