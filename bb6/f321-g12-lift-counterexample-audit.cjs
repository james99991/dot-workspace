'use strict';
const assert=require('node:assert/strict');
const S=12684804112n, VL=8456175616n,Vh=3171265541n,Vc=3176666228n;
const step=32256n*49156n, K=253n, M=K*S;
const mod=(a,m)=>(a%m+m)%m;
function pm(a,n,m) {
  let x=1n;
  for(a=mod(a,m);n;n>>=1n,a=a*a%m) if(n&1n)x=x*a%m;
  return x;
}
function exact(num,den) { assert.equal(num%den,0n); return num/den; }
function make(j0,t) {
  const j=j0+49156n*t,h=20892n+32256n*j;
  const E=103592206456n*pm(2n,h,M)-Vh*h+656433147596n;
  return { j,h, passes:mod(E,M)===0n };
}
assert.equal(step,1585575936n);
let first;
for(let t=0n;t<=44n&&!first;t++) for(const j0 of [4456n,24219n,30454n,35269n]){
  const R=make(j0,t);
  if(R.passes){ first={...R,j0,t}; break; }
}
assert.deepEqual(first,{j:2187083n,h:70546570140n,passes:true,j0:24219n,t:44n});
const {j,h,j0,t}=first;
const nU=258052n,nW=12289n,o=384n;
const n=nU*nW*4n*K*o;
const P=pm(2n,h,n);
const U=exact(327680n*P-64513n*h-304160n,nU);
const W=exact(8n*P+60n-3n*U,nW);
const V=exact(U+4096n*W-h-21n,4n);
const D=exact(5n*P,2n);
const A=exact(V+3n*D+52n,K);
const A0=A+D-h-4n;
const Z=D+18n-63n*A;
assert.equal(mod(V,16n),8n);
assert.equal(mod(A0,16n),12n); // allowed even valuation 2
assert.equal(mod(253n*Z+63n*V-160n*P-1278n,o),0n);
// Verify signs and exact guarded identities symbolically in P=2^h.
// A form [a,b,d] denotes (a*P+b)/d, so no huge power is materialized.
const con=n=>[0n,n,1n], scale=(x,k)=>[x[0]*k,x[1]*k,x[2]];
const add=(x,y)=>[x[0]*y[2]+y[0]*x[2],x[1]*y[2]+y[1]*x[2],x[2]*y[2]];
const sub=(x,y)=>add(x,scale(y,-1n));
const div=(x,k)=>[x[0],x[1],x[2]*k];
function same(x,y) { const z=sub(x,y);assert.equal(z[0],0n);assert.equal(z[1],0n); }
function atLeast(x,n=0n) {
  assert.ok(x[0]>=0n && x[0]*(1n<<64n)+x[1]>=n*x[2]);
}
assert.ok(h>=64n);
const pL=[1n,0n,1n];
const uL=[327680n,-64513n*h-304160n,nU];
const wL=div(sub(add(scale(pL,8n),con(60n)),scale(uL,3n)),nW);
const vL=div(sub(add(uL,scale(wL,4096n)),con(h+21n)),4n);
const dL=div(scale(pL,5n),2n);
const aL=div(add(add(vL,scale(dL,3n)),con(52n)),253n);
const zL=sub(add(dL,con(18n)),scale(aL,63n));
const bL=sub(add(aL,dL),con(h+6n));
same(scale(vL,S),[VL,-Vh*h-Vc,1n]);
same(scale(aL,M),[103592206456n,-Vh*h+656433147596n,1n]);
same(add(add(scale(vL,12n),wL),con(3n*h+3n)),scale(pL,8n));
same(add(vL,scale(zL,3n)),add(scale(aL,64n),con(2n)));
atLeast(uL); atLeast(wL); atLeast(vL,2n); atLeast(aL,2n);
atLeast(zL,4n); atLeast(bL);
for(let f=0n;f<3n;f++){
  atLeast(sub(add(add(aL,dL),con(6n*f+2n)),scale(aL,4n**(f+1n))));
}
atLeast(sub(scale(zL,4n),vL),2n);
atLeast(sub(scale(vL,3n),scale(zL,4n)),3n);
assert.equal(mod(V,2n),0n);

const result={j0:Number(j0),t:Number(t),j:Number(j),h:Number(h),g:2,m:3,
  Umod64:Number(mod(U,64n)),Wmod64:Number(mod(W,64n)),Vmod64:Number(mod(V,64n)),
  preFarAmod384:Number(mod(A,o)),preparedResetAmod384:Number(mod(A0,o)),
  Zmod384:Number(mod(Z,o)),preparedGuardsVerified:true,blankReachabilityEstablished:false};
console.log(JSON.stringify(result));
